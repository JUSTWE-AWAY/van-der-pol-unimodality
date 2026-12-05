"""Exact a posteriori uniform sensitivity certificate on a symmetric mu box.

Reads arbitrary finite rational candidates and reconstructs all polynomial
residuals in original equations. Coefficient L1 norms bound the full cubes.
The analytic weighted-contraction inequalities are documented separately.
"""
from __future__ import annotations
from fractions import Fraction as F
import argparse
import hashlib
import json
from pathlib import Path
from time import perf_counter
from exact_poly3 import Poly,self_test

BASE=Path(__file__).resolve().parent
GRID=10**15


def up(q,scale=GRID):
    q=F(q); return F(-((-q.numerator*scale)//q.denominator),scale)


def down(q,scale=GRID):
    q=F(q); return F((q.numerator*scale)//q.denominator,scale)


def residuals(U,P,Z,W,T,B,mu,h):
    S=1-T*T
    U2=U*U; U3=U2*U; U4=U2*U2
    P2=P*P; P3=P2*P
    D0=T*U*(U.derivative(0)*F(1,h))+U2-2*S-2*mu*B*T*U
    D1=T*U2*(P.derivative(0)*F(1,h))+(U2+2*S)*P-2*B*T*U2
    D2=T*U3*(Z.derivative(0)*F(1,h))+(U3+2*S*U)*Z-4*S*P2
    D3=T*U4*(W.derivative(0)*F(1,h))+(U4+2*S*U2)*W-12*S*U*P*Z+12*S*P3
    return D0,D1,D2,D3


def errors(L,Ms,Ds):
    # L and Ms are rational global candidate bounds; Ds are exact residual caps.
    assert L>0
    Eu=up(Ds[0]/L)
    c=down(L-Eu,1000)
    assert c>0 and c<=L-Eu
    MP,MZ,MW=Ms
    Ep=up(Ds[1]/c**2+4*Eu*MP/c**3)
    Ez=up(Ds[2]/c**3+4*Eu*MZ/c**3+
          4*(2*MP+Ep)*Ep/c**3+12*MP**2*Eu/c**4)
    Ew=up(Ds[3]/c**4+4*Eu*MW/c**3+
          12*(Ep*(MZ+Ez)+MP*Ez)/c**3+36*MP*MZ*Eu/c**4+
          12*(3*MP**2+3*MP*Ep+Ep**2)*Ep/c**4+48*MP**3*Eu/c**5)
    return c,(Eu,Ep,Ez,Ew)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--candidate',required=True)
    ap.add_argument('--out',required=True)
    args=ap.parse_args()
    src=(BASE/args.candidate).resolve(); out=(BASE/args.out).resolve()
    assert src.is_relative_to(BASE) and out.is_relative_to(BASE) and not out.exists()
    self_test()
    data=json.loads(src.read_text(encoding='utf-8'))
    assert data['format']=='weak-sensitive-polys-v1' and data['state_names']==['u','p','z','w']
    bl,bh=map(F,data['b']); m=F(data['mu_radius']); scale=int(data['scale']); deg=data['degree']
    assert bl==4 and bh==F(4047,2000)**2 and m>0 and scale>0
    x,y,z=map(Poly.variable,range(3))
    b=(bl+bh)/2+(bh-bl)/2*y
    mu=m*z
    L=None; M=[F(0)]*3; DD=[F(0)]*4
    current=F(0); last_states=None; receipts=[]; start=perf_counter()
    for i,cell in enumerate(data['time_cells']):
        lo,hi=map(F,(cell['lo'],cell['hi'])); assert lo==current and lo<hi<=1
        h=(hi-lo)/2
        states=[]
        for terms in cell['states']:
            c={}
            for k,v in terms:
                k=tuple(k); assert len(k)==3 and all(type(j) is int and 0<=j<=d for j,d in zip(k,deg))
                assert type(v) is int and v and k not in c
                c[k]=v
            states.append(Poly(c,scale))
        assert len(states)==4
        U,P,Z,W=states
        if last_states is not None:
            assert all(a.at_unit(0,1)==s.at_unit(0,-1) for a,s in zip(last_states,states))
        # Exact candidate chart bounds on the full parameter cube.
        L0=U.bounds()[0]; assert L0>0
        L=L0 if L is None else min(L,L0)
        MC=[s.l1() for s in (P,Z,W)]
        M=[max(a,b) for a,b in zip(M,MC)]
        T=(hi+lo)/2+h*x
        B=b*(1-T*T)**2-1
        residuals_=residuals(U,P,Z,W,T,B,mu,h)
        ds=[p.l1() for p in residuals_]
        DD=[max(a,b) for a,b in zip(DD,ds)]
        current=hi; last_states=states
        rec={'lo':str(lo),'hi':str(hi),'L0':str(L0),'M':[str(q) for q in MC],
             'D':[str(q) for q in ds], 'degrees':[p.degree() for p in residuals_]}
        receipts.append(rec)
        print('CELL',i+1,'L',float(L0),'D',[float(v) for v in ds],
              'seconds',round(perf_counter()-start,2),flush=True)
    assert current==1 and last_states is not None
    # W(a,mu)+W(a,-mu) represents G''' with one reflected parameter.
    W=last_states[3].at_unit(0,1)
    WG=W+W.reflect(2)
    glo,ghi=WG.bounds()
    Lr=down(L); Mr=[up(x) for x in M]; Dr=[up(x) for x in DD]
    c,E=errors(Lr,Mr,Dr)
    lower=glo-2*E[-1]; upper=ghi+2*E[-1]
    # At b=b_max, exact G_mu(a,0)=pi*(b-4)/8 >=3*(b-4)/8.
    # G''(0)=0 and G''' >= lower; integration gives G(mu)/mu >= below.
    positive_upper_a=3*(bh-4)/8 + min(F(0),lower)*m*m/6
    passed=upper<0 and positive_upper_a>0
    result={'candidate':args.candidate,'candidate_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),
            'b':[str(bl),str(bh)],'m':str(m),'cell_count':len(receipts),'candidate_L':str(Lr),
            'candidate_M':[str(q) for q in Mr],'residual_D':[str(q) for q in Dr],
            'true_and_candidate_u_lower':str(c),'uniform_errors':[str(q) for q in E],
            'candidate_G3_bounds':[str(glo),str(ghi)],'true_G3_bounds':[str(lower),str(upper)],
            'G_over_mu_at_bmax_lower':str(positive_upper_a),'cells':receipts,
            'status':'PASS' if passed else 'NOT_CERTIFIED','runtime_seconds':perf_counter()-start}
    out.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print('L',float(Lr),'c',float(c),'M',[float(x) for x in Mr],'D',[float(x) for x in Dr],flush=True)
    print('ERRORS',[float(x) for x in E], 'candidateG3',[float(glo),float(ghi)],flush=True)
    print('TRUE G3 interval',[float(lower),float(upper)],'G/mu at bmax lower',float(positive_upper_a),flush=True)
    print('PASS' if passed else 'NOT_CERTIFIED',flush=True)
    if not passed: raise SystemExit(2)


if __name__=='__main__':
    main()
