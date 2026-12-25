# SPDX-License-Identifier: Apache-2.0
"""Finite exact tests of composition and matrix hashing; not an implementation of TU."""
from fractions import Fraction
from itertools import combinations
from collections import Counter
from random import Random
from math import ceil, log2

rng = Random(20261225)

def parity(x): return x.bit_count() & 1

def tv_one(S, N):
    return Fraction(sum(abs(sum(1-2*parity(s & x) for x in S)) for s in range(1<<N)), 2*(1<<N)*len(S))

def tv_joint(S,N,reuse=False):
    D=1<<N
    total=0
    for s in range(D):
        for t in ([s] if reuse else range(D)):
            h=Counter((parity(x&s),parity(x&t)) for x in S)
            total+=sum(abs(4*h[z]-len(S)) for z in [(0,0),(0,1),(1,0),(1,1)])
    return Fraction(total, 8*len(S)*D*(1 if reuse else D))

# Exact composition: flat source, independent second seed, and all tiny fibers counted.
N=4; D=1<<N
err2=max(tv_one(S,N) for S in combinations(range(D),2))
assert err2 == Fraction(1,4)
composition=0; fibers=0
for _ in range(80):
    S=rng.sample(range(D),8)
    e1=tv_one(S,N)
    bad=0
    for s in range(D):
        for z in [0,1]:
            F=[x for x in S if parity(s&x)==z]
            if 0<len(F)<2: bad+=len(F)
            if len(F)>=2: assert tv_one(F,N)<=err2; fibers+=1
    bad=Fraction(bad,D*len(S))
    assert bad<=Fraction(1,2)
    assert tv_joint(S,N)<=e1+err2+bad
    assert tv_joint(S,N,True)>=Fraction(1,2)
    composition+=1

# GF(2^m), fixed verified irreducible polynomials via multiplicative bijectivity.
def mul(a,b,m,p):
    r=0
    while b:
        if b&1:r^=a
        b>>=1; a<<=1
        if a>>m:a^=p
    return r

def rank(vs):
    basis={}
    for v in vs:
        while v:
            q=v.bit_length()-1
            if q in basis:v^=basis[q]
            else:basis[q]=v;break
    return len(basis)

hash_checks=0; fourier_checks=0
for N,c,m,p in [(3,1,5,0b100101),(3,2,7,0b10000011),(3,3,9,0b1000010001),(4,2,7,0b10000011)]:
    q=1<<m
    assert q>=4*(1<<c)*N*c
    for a in range(1,q):assert len({mul(a,b,m,p) for b in range(q)})==q
    powers=[]
    for x in range(q):
        row=[1]
        for _ in range(N*c-1):row.append(mul(row[-1],x,m,p))
        powers.append(row)
    for z in range(1,1<<N):
        count=0; roots=[0]*(1<<c)
        for pw in powers:
            v=[]
            for i in range(c):
                a=0
                for j in range(N):
                    if z>>j&1:a^=pw[i*N+j]
                v.append(a)
            count+=1<<(m-rank(v))
            for w in range(1,1<<c):
                a=0
                for i in range(c):
                    if w>>i&1:a^=v[i]
                roots[w]+=a==0
        assert count*(1<<c)==q*sum(roots)
        for w in range(1,1<<c):
            assert roots[w]<=N*c-1
            fourier_checks+=1
        assert Fraction(count,q*q)<=Fraction(5,4*(1<<c))
        hash_checks+=1

# Generic asymptotic recurrence sanity: illustrative constants, not TU constants.
recurrences=0
for L in range(64,4097,16):
    # k represented as 2^L; high threshold exp(C L^(1/3)) with C=8.
    K=(1<<L)-1; h=(256*(L+2)-1).bit_length(); r=K-h
    # use a conservative integral cube-root threshold
    w=1
    while w**3<L:w+=1
    cutoff=1<<(8*w)
    rounds=0
    while r>cutoff:
        r=(4*r+L*L-1)//(L*L)+4*L+3
        rounds+=1
        assert rounds<=L
    # For L>=64 and this cutoff, each high step shrinks by >=L.
    assert rounds<=ceil(L/log2(L))+1
    assert (L+2)*Fraction(1,1<<h)<=Fraction(1,256)
    recurrences+=1

print('composition',composition,'conditional_fibers',fibers,'matrix_collisions',hash_checks,'Fourier_root_bounds',fourier_checks,'recurrences',recurrences)
print('all assertions passed')
