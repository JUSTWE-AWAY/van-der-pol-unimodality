"""Independent exact replay of a sensitivity certificate.

No import of the candidate generator, Kronecker polynomial algebra, or first
checker. Uses direct sparse integer coefficient convolution, and for tight
receipts a two-stage rational power-to-Bernstein transformation. Every cell,
range, seam and final rational inequality is reconstructed.
"""
from fractions import Fraction as F
from math import gcd,comb,prod
from pathlib import Path
import argparse
import hashlib
import json
from time import perf_counter

BASE=Path(__file__).resolve().parent
ZERO=(0,0,0)


class Q:
    def __init__(self,c=None,d=1):
        c={tuple(k):int(v) for k,v in (c or {}).items() if v}
        g=d
        for v in c.values():
            g=gcd(g,v)
            if g==1: break
        self.c={k:v//g for k,v in c.items()}; self.d=d//g
    @staticmethod
    def num(v):
        v=F(v); return Q({ZERO:v.numerator},v.denominator)
    @staticmethod
    def var(j): return Q({tuple(int(i==j) for i in range(3)):1})
    def __add__(self,o):
        if not isinstance(o,Q): o=Q.num(o)
        g=gcd(self.d,o.d); x,y=o.d//g,self.d//g
        z={k:v*x for k,v in self.c.items()}
        for k,v in o.c.items(): z[k]=z.get(k,0)+v*y
        return Q(z,self.d*x)
    __radd__=__add__
    def __neg__(self): return Q({k:-v for k,v in self.c.items()},self.d)
    def __sub__(self,o):
        if not isinstance(o,Q): o=Q.num(o)
        return self+(-o)
    def __rsub__(self,o): return -self+o
    def __mul__(self,o):
        if not isinstance(o,Q):
            v=F(o); return Q({k:v.numerator*x for k,x in self.c.items()},self.d*v.denominator)
        if not self.c or not o.c: return Q()
        if set(self.c)=={ZERO}: return o*F(self.c[ZERO],self.d)
        if set(o.c)=={ZERO}: return self*F(o.c[ZERO],o.d)
        left,right=(self.c,o.c) if len(self.c)>=len(o.c) else (o.c,self.c)
        z={}; get=z.get
        right=list(right.items())
        for (i,j,k),x in left.items():
            for (l,m,n),y in right:
                h=(i+l,j+m,k+n); z[h]=get(h,0)+x*y
        return Q(z,self.d*o.d)
    __rmul__=__mul__
    def pow(self,n):
        p=Q.num(1)
        for _ in range(n): p=p*self
        return p
    def diff(self,j):
        z={}
        for k,v in self.c.items():
            if k[j]:
                h=list(k); h[j]-=1; z[tuple(h)]=v*k[j]
        return Q(z,self.d)
    def at(self,j,s):
        z={}
        for k,v in self.c.items():
            h=list(k); h[j]=0; h=tuple(h)
            z[h]=z.get(h,0)+v*s**k[j]
        return Q(z,self.d)
    def reflected(self,j): return Q({k:v*(-1)**k[j] for k,v in self.c.items()},self.d)
    def degree(self): return tuple(max((k[j] for k in self.c),default=0) for j in range(3))
    def l1(self): return F(sum(map(abs,self.c.values())),self.d)
    def range(self):
        c=self.c.get(ZERO,0); r=sum(abs(v) for k,v in self.c.items() if k!=ZERO)
        return F(c-r,self.d),F(c+r,self.d)


def bernstein(q,intervals=((-1,1),(-1,1),(-1,1))):
    d=q.degree(); C={k:F(v,q.d) for k,v in q.c.items()}
    for axis,(lo,hi) in enumerate(intervals):
        lo,hi=F(lo),F(hi)
        # First independently substitute x=lo+(hi-lo)*s in power basis.
        power={}
        for key,v in C.items():
            k=key[axis]
            for j in range(k+1):
                h=key[:axis]+(j,)+key[axis+1:]
                power[h]=power.get(h,F(0))+v*comb(k,j)*lo**(k-j)*(hi-lo)**j
        # Then use s^j = sum_{i=j}^n C(i,j)/C(n,j) * Bernstein_i.
        B={}; n=d[axis]
        for key,v in power.items():
            j=key[axis]
            if not v: continue
            for i in range(j,n+1):
                h=key[:axis]+(i,)+key[axis+1:]
                B[h]=B.get(h,F(0))+v*F(comb(i,j),comb(n,j))
        C={k:v for k,v in B.items() if v}
    values=list(C.values())
    if len(C)<prod(x+1 for x in d): values.append(F(0))
    return min(values),max(values)


def ceil_to(x,d):
    n=(F(x)*d).numerator; den=(F(x)*d).denominator
    return F(-((-n)//den),d)


def floor_to(x,d):
    q=F(x)*d
    return F(q.numerator//q.denominator,d)


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--certificate',required=True)
    p.add_argument('--out',required=True)
    a=p.parse_args()
    certfile=(BASE/a.certificate).resolve(); out=(BASE/a.out).resolve()
    assert certfile.is_relative_to(BASE) and out.is_relative_to(BASE) and not out.exists()
    cert=json.loads(certfile.read_text(encoding='utf-8'))
    assert cert['status']=='PASS'
    src=(BASE/cert['candidate']).resolve(); assert src.is_relative_to(BASE)
    raw=src.read_bytes(); sha=hashlib.sha256(raw).hexdigest()
    assert sha==cert['candidate_sha256']
    d=json.loads(raw)
    assert d['format']=='weak-sensitive-polys-v1' and d['state_names']==['u','p','z','w']
    b0,b1=map(F,d['b']); m=F(d['mu_radius']); assert (b0,b1)==(F(4),F(4047,2000)**2) and m>0
    assert [b0,b1]==list(map(F,cert['b'])) and F(cert['m'])==m
    tight='endpoint_range_methods' in cert
    use_rb=cert.get('bernstein_residual',False)
    degree=d['degree']; scale=int(d['scale']); assert scale>0
    T0,B0,M0=map(Q.var,range(3))
    b=(b0+b1)/2+(b1-b0)/2*B0; mu=m*M0
    current=F(0); prev=None; Ls=[]; Ms=[]; Ds=[]; start=perf_counter()
    assert len(d['time_cells'])==len(cert['cells'])==cert['cell_count']
    for i,(c,reported) in enumerate(zip(d['time_cells'],cert['cells'])):
        lo,hi=map(F,(c['lo'],c['hi'])); assert 0<=lo<hi<=1 and lo==current
        assert [lo,hi]==list(map(F,(reported['lo'],reported['hi'])))
        P=[]
        for s in c['states']:
            z={}
            for key,v in s:
                k=tuple(key); assert len(k)==3 and all(type(x) is int and 0<=x<=n for x,n in zip(k,degree))
                assert type(v) is int and v and k not in z; z[k]=v
            P.append(Q(z,scale))
        assert len(P)==4
        u,p,z,w=P
        if prev is not None:
            assert all(not (f.at(0,1)-g.at(0,-1)).c for f,g in zip(prev,P))
        ll=u.range()[0]
        mm=[x.l1() for x in (p,z,w)]
        if tight:
            ll=max(ll,bernstein(u)[0]); mm=[min(x,max(map(abs,bernstein(q)))) for x,q in zip(mm,(p,z,w))]
        assert ll>0 and ll==F(reported['L0']) and mm==list(map(F,reported['M']))
        Ls.append(ll); Ms.append(mm)
        h=(hi-lo)/2; t=(hi+lo)/2+h*T0; s=1-t*t; B=b*s*s-1
        # Direct independent coefficient convolution, residual in equation order.
        u2=u*u; u3=u2*u; u4=u3*u; p2=p*p
        slopes=[q.diff(0)*F(1,h) for q in P]
        res=(u*(t*slopes[0]+u-2*mu*B*t)-2*s,
             u2*(t*slopes[1]+p-2*B*t)+2*s*p,
             u3*(t*slopes[2]+z)+2*s*u*z-4*s*p2,
             u4*(t*slopes[3]+w)+2*s*u2*w-12*s*u*p*z+12*s*p2*p)
        dd=[r.l1() for r in res]
        if use_rb: dd=[min(x,max(map(abs,bernstein(r)))) for x,r in zip(dd,res)]
        assert dd==list(map(F,reported['D']))
        assert [list(r.degree()) for r in res]==reported['degrees']
        Ds.append(dd); current=hi; prev=P
        print('REPLAY CELL',i+1,'exact residual bounds match; seconds',round(perf_counter()-start,2),flush=True)
    assert current==1
    L=floor_to(min(Ls),10**15); M=[ceil_to(max(row[k] for row in Ms),10**15) for k in range(3)]
    D=[ceil_to(max(row[k] for row in Ds),10**15) for k in range(4)]
    assert L==F(cert['candidate_L']) and M==list(map(F,cert['candidate_M'])) and D==list(map(F,cert['residual_D']))
    E0=ceil_to(D[0]/L,10**15); c=floor_to(L-E0,1000); assert c>0
    pp,zz,ww=M
    E1=ceil_to(D[1]/c**2+4*E0*pp/c**3,10**15)
    E2=ceil_to(D[2]/c**3+4*E0*zz/c**3+4*(2*pp+E1)*E1/c**3+12*pp**2*E0/c**4,10**15)
    E3=ceil_to(D[3]/c**4+4*E0*ww/c**3+12*(E1*(zz+E2)+pp*E2)/c**3+36*pp*zz*E0/c**4+
               12*(3*pp**2+3*pp*E1+E1**2)*E1/c**4+48*pp**3*E0/c**5,10**15)
    assert c==F(cert['true_and_candidate_u_lower']) and [E0,E1,E2,E3]==list(map(F,cert['uniform_errors']))
    W=prev[3].at(0,1); WG=W+W.reflected(2)
    lo,hi=WG.range()
    if tight:
        g2=bernstein(WG)
        assert all(k[2]%2==0 for k in WG.c)
        even=Q({(i,j,k//2):v for (i,j,k),v in WG.c.items()},WG.d)
        g3=bernstein(even,((-1,1),(-1,1),(0,1)))
        assert [[lo,hi],list(g2),list(g3)]==[list(map(F,z)) for z in cert['endpoint_range_methods']]
        lo=max(lo,g2[0],g3[0]); hi=min(hi,g2[1],g3[1])
    assert [lo,hi]==list(map(F,cert['candidate_G3_bounds']))
    lower,upper=lo-2*E3,hi+2*E3
    bracket=3*(b1-4)/8+min(F(0),lower)*m*m/6
    assert [lower,upper]==list(map(F,cert['true_G3_bounds'])) and upper<0
    assert bracket==F(cert['G_over_mu_at_bmax_lower']) and bracket>0
    record={'certificate':a.certificate,'certificate_sha256':hashlib.sha256(certfile.read_bytes()).hexdigest(),
            'candidate':cert['candidate'],'candidate_sha256':sha,'m':str(m),'cells':len(Ls),'status':'PASS',
            'true_G3_bounds':[str(lower),str(upper)],'G_over_mu_at_bmax_lower':str(bracket),
            'runtime_seconds':perf_counter()-start,'method':'independent direct sparse integer convolution'}
    out.write_text(json.dumps(record,indent=2)+'\n',encoding='utf-8')
    print('PASS independent full coefficient/rational replay, m',m,'G3',[float(lower),float(upper)],flush=True)


if __name__=='__main__': main()
