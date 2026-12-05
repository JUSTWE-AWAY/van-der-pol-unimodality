#!/usr/bin/env python3
"""Independent exact checker for the coordinator's cubic residual certificate.

Does not import either coordinator module. The polynomial identities and
integer scales below use 2*D times a common denominator, and Bernstein
coefficients are compared as integer ratios. Expected endpoints are explicit.
"""

import argparse
from fractions import Fraction as F
import gzip
import json
from math import comb
from pathlib import Path
from time import perf_counter


AN, AD = 4047, 2000
A = F(AN, AD)
T, M, Q, ERR = 1 << 18, 1 << 16, 1 << 44, 1 << 44
FA = A**3/3-A


def need(condition, reason):
    if not condition:
        raise ValueError(reason)


def conv(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i in range(len(a)):
        for j in range(len(b)):
            c[i+j] += a[i]*b[j]
    return c


def bernstein(a):
    n = len(a)-1
    return [F(sum(a[j]*comb(n-j, k-j) for j in range(k+1)), comb(n,k))
            for k in range(n+1)]


def extra(a, i):
    return a[i] if i < len(a) else 0


def interval_defect(k, sign, left, right):
    t0, y0, d0 = left
    t1, y1, d1 = right
    h = t1-t0
    need(0 <= t0 < t1 <= T, "nonincreasing or out-of-range time nodes")
    # P(z)=V(z)/(T*Q), where z is normalized time on this segment.
    v = [T*y0, h*d0, 3*T*(y1-y0)-h*(2*d0+d1),
         2*T*(y0-y1)+h*(d0+d1)]
    pmin = min(bernstein(v))/(T*Q)
    need(pmin > 0, "nonpositive cubic lower bound")

    # W(t)=1-t^2=C(z)/T^2; B(t)=A^2*W^2-1=B(z)/(AD^2*T^4).
    c = [T*T-t0*t0, -2*t0*h, -h*h]
    b = [AN*AN*x for x in conv(c,c)]
    b[0] -= AD*AD*T**4
    v2 = conv(v,v)
    bzv = conv(b,conv([t0,h],v))

    # If D=t*P*P_t+P^2-2(1-t^2)-2*sign*mu*t*B*P,
    # the following compute G=2*L*D, L=AD^2*T^6*M*h*Q^2.
    # Use (V^2)'=2*V*V' rather than separate polynomial multiplication.
    common = AD*AD*T**4*M
    pol = []
    for j in range(9):
        vterm = t0*(j+1)*extra(v2,j+1)+h*(j+2)*extra(v2,j)
        cterm = 4*h*Q*Q*extra(c,j)
        pol.append(common*(vterm-cterm)-4*sign*k*h*Q*bzv[j])
    lden = AD*AD*T**6*M*h*Q*Q
    dmax = max(abs(z) for z in bernstein(pol))/(2*lden)
    defect = dmax/pmin
    # Exact upward rounding of the contribution to the endpoint error.
    error_scaled = defect*F(h,T)*ERR
    return (error_scaled.numerator+error_scaled.denominator-1)//error_scaled.denominator


def endpoint(k, sign, nodes):
    need(isinstance(nodes,list) and len(nodes)>=2, "insufficient time nodes")
    need(all(isinstance(p,list) and len(p)==3 and all(type(x) is int for x in p)
             for p in nodes), "noninteger or malformed time node")
    need(nodes[0][0] == 0 and nodes[-1][0] == T, "time coverage mismatch")
    error = sum(interval_defect(k,sign,left,right) for left,right in zip(nodes,nodes[1:]))
    return F(nodes[-1][1],Q), F(error,ERR), len(nodes)-1


def loss(lo,hi):
    # Convex-in-u Jensen defect: the plus shoot's continuous lower bound
    # is max(2/5,min(1,mu_lo*f(A)/A)). These are exact global constants.
    m = max(F(2,5),min(F(1),F(lo,M)*FA/A))
    return (A*A-1)**2*F(hi-lo,M)**2/(15*m**3)


def audit(path, lo_expect, hi_expect, extend_zero):
    need(A*A-1>F(49,16) and FA>F(2,3) and F(2,5)*A<F(5,6),
         "constant inequalities do not hold")
    with gzip.open(path,"rt",encoding="utf-8") as source:
        cert = json.load(source)
    need(cert["format"]=="vdp-scalar-residual-v1", "unknown certificate version")
    cells, raw = cert["cells"], cert["nodes"]
    need(isinstance(cells,list) and cells, "empty parameter cell list")
    need(all(isinstance(c,list) and len(c)==2 and all(type(x) is int for x in c)
             for c in cells), "invalid parameter cells")
    need(cells[0][0]==lo_expect and cells[-1][1]==hi_expect and
         cert["range"]==[lo_expect,hi_expect], "expected parameter range mismatch")
    here = lo_expect
    for lo,hi in cells:
        need(0<lo==here<hi, "parameter gap or invalid interval")
        here=hi
    active = {x for c in cells for x in c}
    need({str(x) for x in active}==set(raw), "unexpected/missing parameter node")

    gaps, segments = {}, 0
    for k in sorted(active):
        minus,plus = raw[str(k)]
        um,em,nm = endpoint(k,-1,minus)
        up,ep,np = endpoint(k,+1,plus)
        gaps[k] = up-um-ep-em
        segments += nm+np
    surplus, span = min((min(gaps[lo],gaps[hi])-loss(lo,hi),(lo,hi)) for lo,hi in cells)
    need(surplus>0,"nonpositive parameter-cell lower bound")
    print(f"AUDIT PASS [{F(lo_expect,M)},{F(hi_expect,M)}] {len(cells)} cells, "
          f"{len(active)} nodes, {segments} segments")
    print(f"Exact minimum margin {surplus} ({float(surplus):.12g}) in [{F(span[0],M)},{F(span[1],M)}]")

    if extend_zero:
        h=F(lo_expect,M)
        c0=1-(A*A-1)*h
        need(c0>0,"invalid zero-extension lower bound")
        margin=gaps[lo_expect]-4*(A*A-1)**2*h*h/(15*c0**3)
        need(margin>0,"nonpositive zero-extension factor")
        print(f"AUDIT PASS (0,{h}]: normalized strict margin {margin} ({float(margin):.12g})")


def grid(s):
    v=F(s)*M
    if v.denominator!=1 or v<=0:
        raise argparse.ArgumentTypeError("not a positive parameter-grid point")
    return v.numerator


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("certificate",type=Path)
    p.add_argument("--lo",required=True,type=grid)
    p.add_argument("--hi",required=True,type=grid)
    p.add_argument("--extend-zero",action="store_true")
    args=p.parse_args()
    start=perf_counter()
    audit(args.certificate,args.lo,args.hi,args.extend_zero)
    print(f"Independent integer/Fraction audit elapsed {perf_counter()-start:.3f}s")


if __name__=="__main__":
    main()
