#!/usr/bin/env python3
"""Independent arithmetic/parser replay of ODANI_UNIMODAL_V1.

No import of the generator or companion integer verifier. Residuals are
constructed by generic rational-polynomial operations directly from the
mathematical formulas. Bernstein evaluation uses a common n! scale instead
of the primary verifier's per-coefficient binomial scaling.
"""

import argparse
from collections import Counter
from fractions import Fraction as F
import gzip
from math import comb, factorial, gcd
from pathlib import Path
from time import perf_counter
import sys


T=2**30; M=5*2**22; X=2**30; Q=2**48; D=8
WEIGHTS={n:tuple(tuple(comb(k,j)*factorial(j)*factorial(n-j) for j in range(k+1))
                 for k in range(n+1)) for n in (D,2*D,3*D,4*D)}


def require(x,why):
    if not x: raise ValueError(why)


class Poly:
    __slots__=("c","den")
    def __init__(self,c,den=1):
        if isinstance(c,F): c,den=[c.numerator],c.denominator
        elif isinstance(c,int): c=[c]
        while len(c)>1 and c[-1]==0: c=c[:-1]
        require(den>0,"negative rational polynomial denominator")
        self.c,self.den=c,den
    @staticmethod
    def lift(other): return other if isinstance(other,Poly) else Poly(other)
    def __add__(self,other):
        other=Poly.lift(other)
        g=gcd(self.den,other.den); p=other.den//g; q=self.den//g
        c=[0]*max(len(self.c),len(other.c))
        for i,x in enumerate(self.c): c[i]+=p*x
        for i,x in enumerate(other.c): c[i]+=q*x
        return Poly(c,self.den*p)
    __radd__=__add__
    def __neg__(self): return Poly([-x for x in self.c],self.den)
    def __sub__(self,other): return self+(-Poly.lift(other))
    def __rsub__(self,other): return Poly.lift(other)+(-self)
    def __mul__(self,other):
        other=Poly.lift(other)
        c=[0]*(len(self.c)+len(other.c)-1)
        for i,x in enumerate(self.c):
            if x:
                for j,y in enumerate(other.c):
                    if y: c[i+j]+=x*y
        return Poly(c,self.den*other.den)
    __rmul__=__mul__
    def deriv(self): return Poly([j*self.c[j] for j in range(1,len(self.c))] or [0],self.den)
    def bern(self,n):
        require(len(self.c)<=n+1,f"degree {len(self.c)-1} exceeds padding {n}")
        # n! * actual normalized Bernstein coefficients, up to the common
        # strictly positive rational denominator self.den.
        return [sum(x*w for x,w in zip(self.c,row)) for row in WEIGHTS[n]]


def signs(poly,n,want,strict=False):
    values=poly.bern(n)
    return all(want*x>0 if strict else want*x>=0 for x in values)


def pos(poly):
    return poly.c[0]+sum(min(0,x) for x in poly.c[1:])>0 or signs(poly,D,+1,True)


def specs(sig,b0,b1,m0,m1,mc):
    # derive directly from the sign of the beta contribution to shoot RHS
    return [(b0 if sig>0 else b1,-1,m0,m1),
            (b1 if sig>0 else b0,1,m0,m1),
            (b0,sig,mc,mc),(b1,-sig,mc,mc)]


def adverse(sig,want,b0,b1): return b1 if sig*want>0 else b0


def check_piece(start,step,arr,sig,b0,b1,m0,m1,mc,mode):
    t=Poly([start,step],T)
    h=F(step,T)
    c=1-t*t
    c2=c*c
    u=[Poly(v,Q) for v in arr[:4]]
    for P,(beta,want,a,b) in zip(u,specs(sig,b0,b1,m0,m1,mc)):
        require(pos(P),"nonpositive u envelope")
        B=F(beta,X)*c2-1
        # h*D_u=t*P*P_z+h*P^2−2h*c−sigma*2h*mu*B*t*P.
        part=t*P*P.deriv()+h*P*P-2*h*c
        slope=(-sig*2*h/M)*B*t*P
        for mu in {a,b}:
            require(signs(part+mu*slope,2*D,want),"u residual sign failure")
    rs=[Poly(v,Q) for v in arr[4:6]]
    u2=[P*P for P in u[:2]]
    for P,want in zip(rs,(-1,1)):
        B=F(adverse(sig,want,b0,b1),X)*c2-1
        # h*D_r = U²*(t*R_z+2h*R−sigma*2h*B)+2h*c*R.
        part=t*P.deriv()+2*h*P-sig*2*h*B
        extra=2*h*c*P
        for U2 in u2:
            require(signs(U2*part+extra,3*D,want),"r residual sign failure")
    if mode=="TRANS":
        P=Poly(arr[6],Q); want=-sig
        ul,uh=u[:2]; rl,rh=rs
        uprod=[u2[0]*ul,u2[0]*uh,u2[1]*ul,u2[1]*uh]
        rprod=[rl*rl,rl*rh,rh*rh]
        deriv=t*P.deriv()+3*h*P
        cP=2*h*c*P
        forc=[4*h*c*R for R in rprod]
        for k,U3 in enumerate(uprod):
            Ulin=F(3-k,3)*ul+F(k,3)*uh
            part=U3*deriv+cP*Ulin
            for force in forc:
                require(signs(part-force,4*D,want),"s residual sign failure")


def initial(arr,sig,b0,b1,mode):
    for c,(_,want,_,_) in zip(arr,specs(sig,b0,b1,1,1,1)):
        v=F(c,Q)
        require(v>0 and want*(v*v-2)>=0,"u initial inequality failure")
    for c,want in zip(arr[4:6],(-1,1)):
        beta=F(adverse(sig,want,b0,b1),X)
        require(want*(F(c,Q)-sig*F(2,3)*(beta-1))>=0,"r initial inequality failure")
    if mode=="TRANS":
        want=-sig; beta=F(b1 if want>0 else b0,X)
        s=F(arr[6],Q); r=F(2,3)*(beta-1)
        require(s>=0 and 8*s*s>=r**4 if want>0 else s<=0 or 8*s*s<=r**4,
                "s initial inequality failure")


def line(source):
    x=source.readline().split()
    require(x,"unexpected EOF or blank line")
    return x


def shoot(source,first,sig,b0,b1,m0,m1,mc,mode):
    curves=7 if mode=="TRANS" else 6
    require(first[0]=="N" and len(first)==curves+2 and int(first[1])==sig,"bad shoot record")
    old=list(map(int,first[2:])); initial(old,sig,b0,b1,mode)
    t=0; steps=0
    data=line(source)
    while data[0]=="S":
        require(len(data)==curves*D+2,"unexpected coefficient count")
        h=int(data[1]); require(0<h<=T-t,"bad time step")
        poly=[[old[i],*map(int,data[2+i*D:2+(i+1)*D])] for i in range(curves)]
        check_piece(t,h,poly,sig,b0,b1,m0,m1,mc,mode)
        old=[sum(p) for p in poly]; t+=h; steps+=1
        data=line(source)
    require(t==T and steps>0,"incomplete time coverage")
    return list(map(lambda x:F(x,Q),old)),steps,data


def do_file(path,start,stats,a,b):
    current=start; local=0; time_pieces=0
    op=gzip.open if path.suffix==".gz" else open
    with op(path,"rt",encoding="ascii") as source:
        require(line(source)==["ODANI_UNIMODAL_V1"],"bad version")
        data=line(source)
        while data!=["END"]:
            require(len(data)==6 and data[0]=="C","bad cell record")
            lo,hi,bl,bh=map(int,data[1:5]); mode=data[5]
            require(0<lo==current<hi and 3*X<bl<bh,"gapped/invalid cell")
            required="INC" if hi<=a else "DEC" if lo>=b else "TRANS" if a<=lo<hi<=b else None
            require(mode==required,"wrong/straddling mode")
            mc=(lo+hi)//2
            m,nm,data=shoot(source,line(source),-1,bl,bh,lo,hi,mc,mode)
            p,np,data=shoot(source,data,+1,bl,bh,lo,hi,mc,mode)
            require(data==["E"],"end of cell missing")
            hlo=p[4]-m[5]; hhi=p[5]-m[4]
            require(hlo<=hhi,"inconsistent H interval")
            variation=max(abs(hlo),abs(hhi))*max(F(mc-lo,M),F(hi-mc,M))
            margin=min(-(p[2]-m[2])-variation,p[3]-m[3]-variation)
            require(margin>0,"root bracket not certified for full parameter interval")
            val=-hhi if mode=="INC" else hlo if mode=="DEC" else p[6]-m[6]
            require(val>0,"derivative sign not strict")
            stats["counts"][mode]+=1; stats["steps"][0]+=nm; stats["steps"][1]+=np
            prev=stats["mins"].get(mode)
            if prev is None or val<prev[0]: stats["mins"][mode]=(val,lo,hi)
            prev=stats["mins"].get("root")
            if prev is None or margin<prev[0]: stats["mins"]["root"]=(margin,lo,hi)
            local+=1; time_pieces+=nm+np; current=hi
            data=line(source)
        require(not source.readline() and local>0,"trailing data or empty cover")
    print(f"AUDIT PASS {path}: [{F(start,M)},{F(current,M)}], {local} cells, {time_pieces} pieces",flush=True)
    return current


def grid(x):
    v=F(x)*M
    require(v.denominator==1 and v>0,"off-grid endpoint")
    return v.numerator


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lo",type=grid,required=True); p.add_argument("--hi",type=grid,required=True)
    p.add_argument("--transition-lo",type=grid,required=True); p.add_argument("--transition-hi",type=grid,required=True)
    p.add_argument("files",type=Path,nargs="+"); x=p.parse_args(); start=perf_counter()
    require(x.lo<x.hi and x.transition_lo<x.transition_hi,"bad declared interval")
    stats={"counts":Counter(),"steps":[0,0],"mins":{}}
    try:
        t=x.lo
        for path in x.files: t=do_file(path,t,stats,x.transition_lo,x.transition_hi)
        require(t==x.hi,"expected coverage end mismatch")
    except (ValueError,OSError,UnicodeError) as e:
        print(f"AUDIT FAIL: {e}",file=sys.stderr); return 1
    print(f"AUDIT VERIFIED [{F(x.lo,M)},{F(x.hi,M)}], modes {dict(stats['counts'])}, steps {stats['steps']}")
    for key,(v,lo,hi) in stats['mins'].items():
        print(f"Minimum {key} margin {v} in [{F(lo,M)},{F(hi,M)}]")
    print(f"Independent rational-polynomial replay elapsed {perf_counter()-start:.3f}s")
    return 0


if __name__=="__main__": sys.exit(main())
