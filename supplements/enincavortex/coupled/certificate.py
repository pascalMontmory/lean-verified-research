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
    a=liquid(p,hi,h,False)
    b=liquid(r,lo,h,True)
    assert 0<=a<=b<=S//100
    return (461*(632*S//1000-b)*(lo+h*a)//(r*(101*S//100)),
            up(461*(632*S//1000-a)*(hi+h*b),p*(101*S//100)))

def verify(step):
    assert (H-L)%step==0 and (H-94000)%step==0
    cold=[]; hot=[]
    lower=[0]; upper=[0]; warm=[0]
    for r in range(H,L,-step):
        a,b=volume(r-step,r,0)
        c,d=volume(r-step,r,2450)
        assert 0<a<=b and 0<c<=d
        cold.append(b); hot.append(c)
        lower.append(lower[-1]+step*a)
        upper.append(upper[-1]+step*b)
        warm.append(warm[-1]+step*d)
    # Minimum warm volume over this cell AND every lower pressure.
    for i in range(len(hot)-2,-1,-1):hot[i]=min(hot[i],hot[i+1])
    ref=(H-94000)//step
    worst=0
    count=0
    for i in range(ref):
        if 2*upper[i+1]<lower[ref]-50*S:continue
        # If w>=B/D v then hot head >= (B/D)^2 (cold head + 50) - 50.
        target=up(B*B*(lower[i]+50*S),D*D)-50*S
        j=bisect_left(warm,target)-1
        assert 0<=j<len(hot)
        # rho_hot/rho_cold = alpha_cold/alpha_hot
        ratio=up(S*cold[i],hot[j])
        if ratio>worst:
            worst=ratio
            where=(H-(i+1)*step,H-i*step,H-j*step)
        count+=1
    assert count>0
    print('step',step,'cells',count,'max ratio <=',worst,'/',S,'limiting cell and warm ceiling Pa',where)
    print('reference speed bounds in micrometres/s',isqrt((lower[ref]+50*S)*10**12//S),isqrt((upper[ref]+50*S)*10**12//S)+1)
    assert worst*1000000 < 997761*S
    assert worst*D*D < B*B*S

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    verify(2)
    verify(1)
