#!/usr/bin/env python3
"""Integer-only checker of triangular scalar shooting/variation barriers.

The generator is not imported. All curve coefficients, mesh and parameter
coordinates are integers; Fraction is used only to display exact receipts.
"""

import argparse
from collections import Counter
from fractions import Fraction
import gzip
from math import comb
from pathlib import Path
import sys
from time import perf_counter


T, M, X, Q = 1 << 30, 5 << 22, 1 << 30, 1 << 48
DEG = 8
MAGIC = "ODANI_UNIMODAL_V1"
ROWS = {n: tuple(tuple(comb(n-j,k-j) for j in range(k+1))
                 for k in range(n+1)) for n in (DEG,2*DEG,3*DEG,4*DEG)}
CHOOSE = {n: tuple(comb(n,k) for k in range(n+1)) for n in ROWS}


class CertificateError(Exception):
    pass


def need(ok,message):
    if not ok:
        raise CertificateError(message)


def conv(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y:
                    out[i+j]+=x*y
    return out


def at(a,i):
    return a[i] if i<len(a) else 0


def bnums(poly,n):
    need(len(poly)<=n+1,"residual polynomial exceeds declared degree")
    return tuple(sum(x*w for x,w in zip(poly,row)) for row in ROWS[n])


def pos_poly(c):
    if c[0]+sum(min(x,0) for x in c[1:])>0:
        return True
    return min(bnums(c,DEG))>0


def space_polys(t,h):
    z=[t,h]
    c=[T*T-t*t,-2*t*h,-h*h]
    return z,c,conv(c,c)


def bpoly(beta,c2):
    b=[beta*x for x in c2]
    b[0]-=X*T**4
    return b


def u_bernstein(t,h,v,beta,sigma,space=None):
    """Bernstein numerators of 2*(X*T^6*M*Q^2)*h_normalized*D_u.

    Returns (constant part, coefficient of integer mu tick). Uses (V^2)'=2VV'.
    """
    z,c,c2=space if space is not None else space_polys(t,h)
    b=bpoly(beta,c2)
    v2=conv(v,v)
    bzv=conv(b,conv(z,v))
    common=X*T**5*M
    const=4*h*X*T**3*M*Q*Q
    factor=-sigma*4*h*Q
    base=[]; slope=[]
    for j in range(2*DEG+1):
        deriv=t*(j+1)*at(v2,j+1)+h*(j+2)*v2[j]
        base.append(common*deriv-const*at(c,j))
        slope.append(factor*at(bzv,j))
    return bnums(base,2*DEG),bnums(slope,2*DEG)


def u_check(t,h,v,beta,sigma,want,ml,mh,space=None,quality=None):
    if not pos_poly(v):
        return False
    base,slope=u_bernstein(t,h,v,beta,sigma,space)
    # The optional generator-only magnitude cap is not used in final checking.
    if quality is None:
        return all(want*(x+ml*y)>=0 and want*(x+mh*y)>=0 for x,y in zip(base,slope))
    mu,eps_den,tight=quality
    bound=tight*2*h*X*T**5*M*Q*Q//eps_den
    return all(0<=want*(x+ml*y) and 0<=want*(x+mh*y) and
               want*(x+mu*y)<=bound*choose
               for x,y,choose in zip(base,slope,CHOOSE[2*DEG]))


def weighted_derivative_poly(t,h,w,weight):
    # Z W' + weight*H W, with Z=t+h*z.
    return [t*(j+1)*at(w,j+1)+h*(j+weight)*w[j] for j in range(DEG+1)]


def r_residual(t,h,w,v2,beta,sigma,space=None):
    """Integer polynomial X*T^5*Q^3*h_normalized*D_r, with u^2=V2/Q^2."""
    _,c,c2=space if space is not None else space_polys(t,h)
    b=bpoly(beta,c2)
    a=weighted_derivative_poly(t,h,w,2)
    va=conv(v2,a)
    vb=conv(v2,b)
    cw=conv(c,w)
    n=3*DEG
    common=X*T**4
    factor=-sigma*2*h*Q
    extra=2*h*X*T**2*Q*Q
    return [common*va[j]+factor*at(vb,j)+extra*at(cw,j) for j in range(n+1)]


def r_check(t,h,w,ulo,uhi,beta,sigma,want,space=None,quality=None):
    # beta is the adverse beta endpoint. For fixed w, the residual is affine
    # in u^2 and monotone in beta with a known sign, so these two tests suffice.
    for idx,v in enumerate((ulo,uhi)):
        v2=conv(v,v)
        p=r_residual(t,h,w,v2,beta,sigma,space)
        bn=bnums(p,3*DEG)
        if any(want*x<0 for x in bn):
            return False
        if quality is not None and idx==quality[0]:
            _,eps_den,tight=quality
            # |D_r| <= tight*epsilon*u^2 at the local generating curve.
            lim=tight*h*X*T**4*Q//eps_den
            bnlim=bnums(v2,3*DEG)
            if any(want*x>lim*y for x,y in zip(bn,bnlim)):
                return False
    return True


def s_check(t,h,w,ulo,uhi,rlo,rhi,want,space=None):
    """Control all u,r between the two envelopes via Bernstein in u/r.

    The residual is cubic in u and quadratic in r and contains no mixed
    terms between these independent variables. Basis coefficients in those
    normalized interval coordinates give 4 x 3 polynomials in local time z.
    """
    _,c,_=space if space is not None else space_polys(t,h)
    a=weighted_derivative_poly(t,h,w,3)
    ul2=conv(ulo,ulo); uh2=conv(uhi,uhi)
    u3=(conv(ul2,ulo),conv(ul2,uhi),conv(uh2,ulo),conv(uh2,uhi))
    r2=(conv(rlo,rlo),conv(rlo,rhi),conv(rhi,rhi))
    cw=conv(c,w)
    n=4*DEG
    fact1=3*T*T; fact2=2*h*Q*Q; fact3=12*h*Q*Q
    force=[bnums([fact3*x for x in conv(c,r)],n) for r in r2]
    for k,uprod in enumerate(u3):
        ulinear=[(3-k)*x+k*y for x,y in zip(ulo,uhi)]
        first=conv(uprod,a)
        second=conv(cw,ulinear)
        base=bnums([fact1*first[j]+fact2*at(second,j) for j in range(n+1)],n)
        if any(want*(x-y)<0 for addend in force for x,y in zip(base,addend)):
            return False
    return True


def u_specs(sigma,bl,bh,ml,mh,mc):
    # (beta endpoint, desired residual sign, mu interval). Index 0/1 bound
    # the whole rectangle; 2/3 prove the midpoint root signs at betaL/H.
    return ((bl if sigma==1 else bh,-1,ml,mh),
            (bh if sigma==1 else bl,+1,ml,mh),
            (bl,sigma,mc,mc),
            (bh,-sigma,mc,mc))


def adverse_beta(sigma,want,bl,bh):
    return bh if sigma*want>0 else bl


def check_initial(c0,sigma,bl,bh,mode):
    for i,(_,want,_,_) in enumerate(u_specs(sigma,bl,bh,1,1,1)):
        need(c0[i]>0 and want*(c0[i]**2-2*Q*Q)>=0,"incorrect initial u square bound")
    for i,want in [(4,-1),(5,+1)]:
        beta=adverse_beta(sigma,want,bl,bh)
        need(want*(3*X*c0[i]-sigma*2*Q*(beta-X))>=0,"incorrect initial r bound")
    if mode=="TRANS":
        want=-sigma
        beta=bh if want>0 else bl
        c=c0[6]
        if want>0:
            need(c>=0 and 8*c*c*(3*X)**4>=Q*Q*(2*(beta-X))**4,
                 "incorrect initial s upper bound")
        elif c>0:
            need(8*c*c*(3*X)**4<=Q*Q*(2*(beta-X))**4,"incorrect initial s lower bound")


def check_segment(t,h,polys,sigma,bl,bh,ml,mh,mc,mode):
    space=space_polys(t,h)
    for i,(beta,want,lo,hi) in enumerate(u_specs(sigma,bl,bh,ml,mh,mc)):
        need(u_check(t,h,polys[i],beta,sigma,want,lo,hi,space),f"u[{i}] residual/positivity not certified")
    for i,want in [(4,-1),(5,+1)]:
        beta=adverse_beta(sigma,want,bl,bh)
        need(r_check(t,h,polys[i],polys[0],polys[1],beta,sigma,want,space),f"r[{i-4}] residual not certified")
    if mode=="TRANS":
        need(s_check(t,h,polys[6],polys[0],polys[1],polys[4],polys[5],-sigma,space),
             "s residual not certified")


def endpoint_margins(m,p,lo,hi,mc,mode):
    hlo=p[4]-m[5]
    hhi=p[5]-m[4]
    need(hlo<=hhi,"inconsistent H interval")
    maxh=max(abs(hlo),abs(hhi))
    dist=max(mc-lo,hi-mc)
    # Root bracket proved at midpoint, extended within the cell by MVT
    # with the certified interval of H=partial_mu G across betaL..betaH.
    rootlo=-(p[2]-m[2])*M-maxh*dist
    roothi=(p[3]-m[3])*M-maxh*dist
    need(rootlo>0 and roothi>0,"root bracket not certified throughout parameter cell")
    if mode=="INC":
        derivative=-hhi
    elif mode=="DEC":
        derivative=hlo
    elif mode=="TRANS":
        derivative=p[6]-m[6]
    else:
        raise CertificateError("unknown mode")
    need(derivative>0,"requested derivative sign not strict")
    return (rootlo,roothi,derivative,hlo,hhi)


class Reader:
    def __init__(self,path):
        self.path=Path(path)
        op=gzip.open if self.path.suffix==".gz" else open
        self.f=op(path,"rt",encoding="ascii",newline=None)
        self.line=0
    def close(self): self.f.close()
    def next(self):
        line=self.f.readline(); self.line+=1
        if not line: self.error("unexpected file end")
        words=line.split()
        if not words: self.error("blank line")
        return words
    def error(self,msg): raise CertificateError(f"{self.path}:{self.line}: {msg}")
    def ints(self,words,tag,n):
        if words[0]!=tag or len(words)!=n+1: self.error(f"expected {tag} followed by {n} integers")
        try: return tuple(map(int,words[1:]))
        except ValueError: self.error("invalid integer")


def read_shoot(reader,first,sigma,bl,bh,lo,hi,mc,mode):
    count=7 if mode=="TRANS" else 6
    sig,*c0=reader.ints(first,"N",count+1)
    if sig!=sigma: reader.error("wrong shoot order/sign")
    try: check_initial(c0,sigma,bl,bh,mode)
    except CertificateError as e: reader.error(str(e))
    t=0; n=0
    words=reader.next()
    while words[0]=="S":
        h,*tail=reader.ints(words,"S",1+count*DEG)
        if not 0<h<=T-t: reader.error("nonpositive/out-of-range time step")
        polys=[[c0[i],*tail[i*DEG:(i+1)*DEG]] for i in range(count)]
        try: check_segment(t,h,polys,sigma,bl,bh,lo,hi,mc,mode)
        except CertificateError as e: reader.error(f"sigma={sigma},t={t}: {e}")
        c0=[sum(v) for v in polys]
        t+=h; n+=1; words=reader.next()
    if t!=T or n==0: reader.error("incomplete time coverage")
    return c0,n,words


def verify_file(path,expected,stats,mode_expect="ANY",transition=None):
    reader=Reader(path); start=expected; size=0; local_steps=0
    try:
        if reader.next()!=[MAGIC]: reader.error("wrong version")
        words=reader.next()
        while words!=["END"]:
            if len(words)!=6 or words[0]!="C": reader.error("expected cell record")
            try: lo,hi,bl,bh=map(int,words[1:5])
            except ValueError: reader.error("malformed cell coordinates")
            mode=words[5]
            if not 0<lo==expected<hi or not 3*X<bl<bh: reader.error("invalid/gapped parameter or amplitude interval")
            if mode not in ("INC","DEC","TRANS") or mode_expect!="ANY" and mode!=mode_expect:
                reader.error("invalid mode")
            if transition is not None:
                a,b=transition
                required=("INC" if hi<=a else "DEC" if lo>=b else "TRANS" if a<=lo<hi<=b else None)
                if mode!=required: reader.error("inconsistent transition-band coverage")
            mc=(lo+hi)//2
            m,nm,words=read_shoot(reader,reader.next(),-1,bl,bh,lo,hi,mc,mode)
            p,np,words=read_shoot(reader,words,1,bl,bh,lo,hi,mc,mode)
            if words!=["E"]: reader.error("expected end of cell")
            try: margins=endpoint_margins(m,p,lo,hi,mc,mode)
            except CertificateError as e: reader.error(str(e))
            root=min(margins[:2]); derivative=margins[2]
            if stats['root'] is None or root<stats['root'][0]: stats['root']=(root,lo,hi)
            if mode not in stats['margins'] or derivative<stats['margins'][mode][0]:
                stats['margins'][mode]=(derivative,lo,hi)
            stats['counts'][mode]+=1; stats['minus']+=nm; stats['plus']+=np
            expected=hi; size+=1; local_steps+=nm+np
            words=reader.next()
        if reader.f.readline(): reader.error("trailing data after END")
        if not size: reader.error("empty parameter file")
    finally: reader.close()
    print(f"PASS {path}: [{Fraction(start,M)},{Fraction(expected,M)}], {size} parameter cells, {local_steps} time pieces",flush=True)
    return expected


def grid(x):
    v=Fraction(x)*M
    if v.denominator!=1 or v<=0: raise argparse.ArgumentTypeError(f"positive coordinate must be on 1/{M} grid")
    return v.numerator


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lo",required=True,type=grid); p.add_argument("--hi",required=True,type=grid)
    p.add_argument("--mode",choices=("ANY","INC","DEC","TRANS"),default="ANY")
    p.add_argument("--transition-lo",type=grid); p.add_argument("--transition-hi",type=grid)
    p.add_argument("files",nargs="+"); a=p.parse_args()
    transition=None if a.transition_lo is None and a.transition_hi is None else (a.transition_lo,a.transition_hi)
    if a.lo>=a.hi or transition is not None and (None in transition or not a.lo<=transition[0]<transition[1]<=a.hi):
        p.error("invalid declared coverage/transition")
    stats={'root':None,'margins':{},'counts':Counter(),'minus':0,'plus':0}; start=perf_counter()
    try:
        here=a.lo
        for path in a.files: here=verify_file(path,here,stats,a.mode,transition)
        need(here==a.hi,"coverage does not end at declared upper endpoint")
    except (CertificateError,OSError,UnicodeError) as error:
        print(f"FAIL: {error}",file=sys.stderr); return 1
    print(f"VERIFIED [{Fraction(a.lo,M)},{Fraction(a.hi,M)}] modes {dict(stats['counts'])}; "
          f"{stats['minus']} minus and {stats['plus']} plus time pieces")
    v,l,r=stats['root']; print(f"Minimum root bracket margin {v}/{M*Q} in [{Fraction(l,M)},{Fraction(r,M)}]")
    for mode,(v,l,r) in stats['margins'].items():
        print(f"Minimum strict {mode} margin {v}/{Q} in [{Fraction(l,M)},{Fraction(r,M)}]")
    print(f"Integer-only replay elapsed {perf_counter()-start:.3f}s")
    return 0


if __name__=="__main__": sys.exit(main())
