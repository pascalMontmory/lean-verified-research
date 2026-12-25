# SPDX-License-Identifier: Apache-2.0
"""Finite exact tests of the Cayley-anchor lift; not an asymptotic proof."""
from random import Random
from collections import Counter


def mod(a,b):
    while a and a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a


def field(m):
    for p in range((1<<m)|1,1<<(m+1),2):
        if all(mod(p,q) for j in range(1,m//2+1)
               for q in range(1<<j,1<<(j+1))):
            return p
    raise AssertionError('no irreducible')


def mul(a,b,p):
    c=0
    while b:
        if b&1: c ^= a
        a <<= 1; b >>= 1
    return mod(c,p)


def word(k,x,y,p):
    a=1; v=0
    for j in range(k):
        v |= ((a&y).bit_count()%2)<<j
        a=mul(a,x,p)
    return v


def main():
    rng=Random(20261225)
    chars=rectangles=rounding=0
    for k in range(3,8):
        Q=1<<k; m=(3*k).bit_length(); p=field(m); H=1<<m; B=H*H
        C=Counter(word(k,x,y,p) for x in range(H) for y in range(H))
        assert sum(C.values())==B
        for v in range(1,Q):
            walsh=sum(c*(-1 if (v&z).bit_count()%2 else 1) for z,c in C.items())
            assert 0<=walsh<=H*(k-1) and 3*walsh<B
            chars+=1
        for i in (0,1,2,4,8):
            t=i+3; S=B**t
            for _ in range(20):
                lists=[rng.sample(range(Q),rng.randrange(1,Q//4)) for j in range(t+1)]
                r=max(map(len,lists)); dp={a:1 for a in lists[0]}
                for R in lists[1:]:
                    dp={a:sum(v*C[a^b] for b,v in dp.items()) for a in R}
                X=sum(dp.values())
                assert X*(1<<t)<S*r
                rectangles+=1
                for n in ((S+(1<<i)-1)//(1<<i), (S+(1<<i)-1)//(1<<i)+3, 3*S):
                    L=(1<<i)*n; assert S<=L
                    ceil=(L+S-1)//S
                    assert 4*ceil*X<n*r
                    rounding+=1
    # Shared x = 0: all increments lie in {0,1}, so every a in R succeeds.
    k=4; m=(3*k).bit_length(); p=field(m); R={0,1}
    for y in range(1<<m):
        assert word(k,0,y,p) in R
    k=1024; i=20; m=(3*k).bit_length(); t=i+3; n=1<<(k+1); r=1<<(k-3)
    assert 2*m*t<=k+i+1 and m*(t+1)<=k+i+1 and i>=m
    # Saturated row count L is an exact multiple of the shared-seed count.
    L=(1<<i)*n; shared=1<<(m*(t+1))
    assert L%shared==0
    lower=L*r//(1<<m)
    assert lower>=n*r and lower//(n*r)==256
    print('Fourier characters:',chars,'rectangles:',rectangles,'rounding bounds:',rounding)
    print('Shared-x counterexample ratio lower bound:',lower//(n*r))
    print('Independent seed bits:',2*m*t,'available:',k+i+1)
    # Effective capacity obstruction for the shared-x generator.
    k=16384; i=300; m=(3*k).bit_length(); t=i; d=i+4
    A=(16*t+1)*t*d*d; ell=(16*A).bit_length()
    assert 2*m*(d-1)<=k+i+1 and m*d<=k+i+1
    assert 2**(i-m)>16*A+1 and 3<=ell<k
    Q=1<<k; n=2*Q; r=1<<(k-ell); rows=16*A*n+1
    assert rows <= (n<<i)//(1<<m)
    assert rows*r<=2*n*Q and rows*r>16*A*n*r
    print('Capacity witness parameters: A=',A,'codimension=',ell,'deficit/r=',(rows-16*A*n))

if __name__=='__main__': main()
