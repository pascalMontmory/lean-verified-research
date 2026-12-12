"""Directed integer bounds. Every scaled number denotes an integer divided by S."""
from bisect import bisect_left
from math import isqrt
from functools import lru_cache

S=10**14
H=100000
L=93000
B=999
D=1000
def up(a,b):
    assert b>0
    return -((-a)//b)

@lru_cache(None)
def temp(p):
    # floor of 288.15 S (p/H)^(2/7)
    a,b=270*S,290*S
    rhs=(28815*S//100)**7*p*p
    while b-a>1:
        m=(a+b)//2
        if m**7*H*H<=rhs:a=m
        else:b=m
    assert a**7*H*H<=rhs<b**7*H*H
    return a

def saturation(T,upper):
    # e^y between 1+y and 1/(1-y), y=exponent/2^18.
    R=28315*S//100
    n=5420*S*(T-R)
    d=R*T*2**18
    assert -d<n<d
    a=up(S*d,d-n) if upper else S*(d+n)//d
    for _ in range(18):
        a=up(a*a,S) if upper else a*a//S
    return 1228*a

def liquid(p,T,h,upper):
    # upper bound on the root uses lower saturation, and vice versa
    a,b=0,S//100
    while b-a>10**5:
        q=(a+b)//2
        sat=saturation(T+h*q,not upper)
        if p*S*(S//100-q)>sat*(632*S//1000-q):a=q
        else:b=q
    return b if upper else a

def volume(p,r,h):
    lo,hi=temp(p),temp(r)+1
    if h is None: # completely dry, R_d = 461 * .622
        return 461*622*lo//(1000*r),up(461*622*hi,1000*p)
    a=liquid(p,hi,h,False)
    b=liquid(r,lo,h,True)
    assert 0<=a<=b<=S//100
    return (461*(632*S//1000-b)*(lo+h*a)//(r*(101*S//100)),
            up(461*(632*S//1000-a)*(hi+h*b),p*(101*S//100)))

from bisect import bisect_right
class Table:
    def __init__(self,h):
        self.lo=[0]; self.hi=[0]; self.vol=[]
        for r in range(H,L,-1):
            a,b=volume(r-1,r,h)
            assert 0<a<=b
            self.vol.append((a,b))
            self.lo.append(self.lo[-1]+a)
            self.hi.append(self.hi[-1]+b)
        # For larger V use ALL lower pressures. For smaller V use ALL higher ones.
        self.suffix=[a for a,b in self.vol]
        self.prefix=[b for a,b in self.vol]
        for j in range(1,len(self.vol)):
            self.prefix[j]=max(self.prefix[j-1],self.prefix[j])
            self.suffix[-1-j]=min(self.suffix[-j],self.suffix[-1-j])
    def density(self,l,u,wide):
        # At a pressure grid point include both neighbouring cells.
        i=bisect_left(self.hi,l)-1
        j=bisect_right(self.lo,u)
        assert 0<=i<j<=len(self.vol)
        if wide:return S*S//self.prefix[j-1],up(S*S,self.suffix[i])
        items=self.vol[i:j]
        return S*S//max(b for a,b in items),up(S*S,min(a for a,b in items))

def integrated(tab,shape,U,V,n,wide=False):
    # U in millimetres/second, V = enclosure of squared peak scaled by S.
    # Return bounds on mass divided by pi J^2, scaled by S.
    y=U*U*(S//1000000)
    vl,vh=V
    a=b=0
    for i in range(n):
        low=vl*(2*n-i-1)//(2*n)-50*S
        high=up(vh*(2*n-i),2*n)-50*S
        l,h=tab.density(low,high,wide)
        ul=isqrt(S*(y+2*shape*vl*(n-i-1)//n))
        uh=isqrt(S*(y+up(2*shape*vh*(n-i),n)))+1
        a+=l*ul
        b+=h*uh
    return a//(n*vh),up(b,n*vl)

def point(v):
    x=v*v*(S//1000000)
    return x,x

def verify(n):
    v=cold.lo[6000]+50*S,cold.hi[6000]+50*S
    print('rings',n,'V0 micrometres/s',isqrt(v[0]*10**12//S),isqrt(v[1]*10**12//S)+1)
    for k in (0,1):
        m=integrated(cold,k,50000,v,n)
        def compare(u,V,tab=hot):
            lo,hi=integrated(tab,k,u,V,n,True)
            return -1 if hi<m[0] else 1 if lo>m[1] else 0
        def bracket(f,l,r):
            assert f(l)==-1 and f(r)==1
            a,b=l,r
            while b-a>1:
                c=(a+b)//2
                if f(c)<0:a=c
                else:b=c
            d,e=l,r
            while e-d>1:
                c=(d+e)//2
                if f(c)>0:e=c
                else:d=c
            assert a<e and f(a)==-1 and f(e)==1
            return a,e
        tie=bracket(lambda u:compare(u,v),50000,51500)
        print('shape',k,'M/S bounds numerator',m,'switch U mm/s',tie,flush=True)
        dryroot=bracket(lambda w:-compare(50000,point(w),dry),70000,73000)
        print('dry at 50000, peak mm/s',dryroot,flush=True)
        for u in (50000,50500,51000):
            roots=bracket(lambda w:-compare(u,point(w)),70000,73000)
            control=bracket(lambda w:-compare(u,point(w),cold),70000,73000)
            print('U',u,'V mm/s hot',roots,'cooled',control,flush=True)
            assert roots[1]<control[0]
        assert compare(50500,v)==(1 if k==0 else -1)
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    dry,cold,hot=Table(None),Table(0),Table(2450)
    # Root of initial saturation gap (q=0); all integers scaled by S.
    def gap(p):
        return (p*S*10//632-saturation(temp(p)+1,True),
                up(p*S*10,632)-saturation(temp(p),False))
    assert gap(98223)[0]>0>gap(98224)[1]
    print('onset pressure bracket 98223-98224 Pa')
    verify(2048)
    verify(8192)
