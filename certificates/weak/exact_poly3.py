"""Small exact rational 3-variable polynomial algebra for certificates.

Multiplication uses exact signed Kronecker substitution with an explicit
coefficient bound and balanced base decoding. No floating arithmetic.
"""
from fractions import Fraction as F
from math import gcd,prod

ZERO=(0,0,0)


class Poly:
    def __init__(self, coefficients=None, denominator=1):
        assert isinstance(denominator,int) and denominator>0
        self.c={tuple(k):int(v) for k,v in (coefficients or {}).items() if v}
        assert all(len(k)==3 and all(isinstance(i,int) and i>=0 for i in k) for k in self.c)
        if not self.c:
            self.d=1
        else:
            g=denominator
            for z in self.c.values():
                g=gcd(g,z)
                if g==1: break
            self.d=denominator//g
            if g>1:
                self.c={k:v//g for k,v in self.c.items()}

    @classmethod
    def constant(cls,z):
        z=F(z)
        return cls({ZERO:z.numerator},z.denominator)

    @classmethod
    def variable(cls,j):
        return cls({tuple(int(i==j) for i in range(3)):1})

    def degree(self):
        return tuple(max((k[j] for k in self.c),default=0) for j in range(3))

    def __eq__(self,other):
        if not isinstance(other,Poly): other=Poly.constant(other)
        return self.d==other.d and self.c==other.c

    def __add__(self,other):
        if not isinstance(other,Poly): other=Poly.constant(other)
        g=gcd(self.d,other.d)
        p,q=other.d//g,self.d//g
        c={k:p*v for k,v in self.c.items()}
        for k,v in other.c.items():
            c[k]=c.get(k,0)+q*v
        return Poly(c,self.d*p)

    __radd__=__add__

    def __neg__(self):
        return Poly({k:-v for k,v in self.c.items()},self.d)

    def __sub__(self,other):
        if not isinstance(other,Poly): other=Poly.constant(other)
        return self+(-other)

    def __rsub__(self,other):
        return -self+other

    def __mul__(self,other):
        if not isinstance(other,Poly):
            v=F(other)
            return Poly({k:v.numerator*x for k,x in self.c.items()},self.d*v.denominator)
        if not self.c or not other.c: return Poly()
        if set(self.c)=={ZERO}: return other*F(self.c[ZERO],self.d)
        if set(other.c)=={ZERO}: return self*F(other.c[ZERO],other.d)
        c=multiply_int(self.c,other.c)
        return Poly(c,self.d*other.d)

    __rmul__=__mul__

    def __pow__(self,k):
        assert isinstance(k,int) and k>=0
        r=Poly.constant(1); s=self
        while k:
            if k&1: r=r*s
            k>>=1
            if k: s=s*s
        return r

    def derivative(self,j):
        c={}
        for k,v in self.c.items():
            if k[j]:
                l=list(k); l[j]-=1
                c[tuple(l)]=v*k[j]
        return Poly(c,self.d)

    def at_unit(self,j,s):
        assert s in (-1,1)
        c={}
        for k,v in self.c.items():
            l=list(k); l[j]=0; l=tuple(l)
            c[l]=c.get(l,0)+v*s**k[j]
        return Poly(c,self.d)

    def reflect(self,j):
        return Poly({k:v*(-1)**k[j] for k,v in self.c.items()},self.d)

    def l1(self):
        return F(sum(abs(z) for z in self.c.values()),self.d)

    def bounds(self):
        mid=self.c.get(ZERO,0)
        radius=sum(abs(z) for k,z in self.c.items() if k!=ZERO)
        return F(mid-radius,self.d),F(mid+radius,self.d)


def multiply_int(a,b):
    da=tuple(max(k[j] for k in a) for j in range(3))
    db=tuple(max(k[j] for k in b) for j in range(3))
    d=tuple(x+y+1 for x,y in zip(da,db)); N=prod(d)
    # Every output coefficient magnitude is bounded by this product.
    bound=sum(abs(v) for v in a.values())*sum(abs(v) for v in b.values())
    width=max(1,(bound.bit_length()+2+7)//8); bits=8*width
    base=1<<bits; half=base//2
    assert bound<half
    d0,d1,d2=d
    def index(k): return k[0]+d0*(k[1]+d1*k[2])
    def pack(c):
        pos=bytearray(N*width); neg=bytearray(N*width)
        for k,z in c.items():
            i=index(k)*width
            dst=pos if z>0 else neg
            dst[i:i+width]=abs(z).to_bytes(width,'little')
        return int.from_bytes(pos,'little')-int.from_bytes(neg,'little')
    z=pack(a)*pack(b)
    negative=z<0
    assert abs(z)<1<<(bits*N)
    if negative:
        z+=1<<(bits*N)
    chunks=z.to_bytes(N*width,'little')
    carry=0; out={}
    for i in range(N):
        raw=int.from_bytes(chunks[i*width:(i+1)*width],'little')+carry
        if raw>=half:
            digit=raw-base; carry=1
        else:
            digit=raw; carry=0
        if digit:
            assert abs(digit)<=bound
            k=i//(d0*d1); j=(i//d0)%d1; v=i%d0
            out[(v,j,k)]=digit
    assert carry==int(negative)
    return out


def self_test():
    import random
    r=random.Random(20261202)
    for _ in range(40):
        a={(r.randrange(4),r.randrange(3),r.randrange(4)):r.randrange(-10**12,10**12) for j in range(25)}
        b={(r.randrange(4),r.randrange(3),r.randrange(4)):r.randrange(-10**12,10**12) for j in range(25)}
        a={k:v for k,v in a.items() if v}; b={k:v for k,v in b.items() if v}
        expected={}
        for i,x in a.items():
            for j,y in b.items():
                k=tuple(i0+j0 for i0,j0 in zip(i,j))
                expected[k]=expected.get(k,0)+x*y
        assert multiply_int(a,b)=={k:v for k,v in expected.items() if v}
    p=Poly({(1,0,0):2,(0,1,1):-3},7)
    q=Poly({(0,0,0):-5,(0,2,0):4},9)
    assert (p*q).at_unit(0,-1)==p.at_unit(0,-1)*q.at_unit(0,-1)
    assert (p*q).derivative(1)==p.derivative(1)*q+p*q.derivative(1)


if __name__=='__main__':
    self_test()
    print('PASS exact signed Kronecker vs sparse convolution (40 deterministic cases).')
