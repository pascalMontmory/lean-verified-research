# SPDX-License-Identifier: Apache-2.0
# Exact finite checks of affine parity hashing and shifted repair.
from itertools import product, combinations
from fractions import Fraction as F
from random import Random
from math import prod

def dim(s):
    n=len(s); assert n and n & (n-1)==0; return n.bit_length()-1

def spaces(n):
    sub={frozenset([0])}
    for v in range(1,1<<n):
        sub |= {s | frozenset(x^v for x in s) for s in sub}
    return {frozenset(x^v for x in s) for s in sub for v in range(1<<n)}

def stats(R,n):
    mask=(1<<n)-1
    fibers={x:{z>>n for z in R if z&mask==x} for x in range(1<<n)}
    active={x for x in fibers if fibers[x]}
    r=n-dim(active); t=dim(fibers[min(active)])
    diag={x for x in active if x in fibers[x]}
    p=F(len(diag),1<<n)
    offsets={x^y for x in active for y in fibers[x]}
    return fibers,r,t,p,offsets

def hashzero(z,rows):
    return all((z&h).bit_count()%2==0 for h in rows)

def prediction(n,r,tau,p,t):
    if tau>t: return F(0)
    inj=prod(1-F(2**i,2**t) for i in range(tau))
    return inj*(p+(F(1,2**r)-p)*F(2**tau,2**t))

counts=dict(relations=0,hash_matrices=0,odd_fibers=0,shifted_fibers=0,repair_inputs=0,identities=0,ladder_steps=0)
def check(R,n):
    f,r,tau,p,offsets=stats(R,n); counts['relations']+=1
    for t in range(n+1):
        odd=0
        for rows in product(range(1<<n),repeat=t):
            counts['hash_matrices']+=1
            for x,Y in f.items():
                odd+=sum(hashzero(x^y,rows) for y in Y)%2
                counts['odd_fibers']+=1
        assert F(odd,2**(n*(t+1)))==prediction(n,r,tau,p,t)
    d=dim(offsets)
    for z in offsets:
        A={x for x,Y in f.items() if x^z in Y}
        assert n-dim(A)==r+d-tau
        counts['shifted_fibers']+=1
        anchor=min(A); K={x^anchor for x in A}
        C={0}; span=set(K)
        for v in range(1<<n):
            if v not in span:
                C|={v^c for c in C}; span|={v^k for k in span}
        assert len(C)*len(K)==1<<n
        V={y^min(f[anchor]) for y in f[anchor]}
        piv=next(sum(1<<i for i in inds) for inds in combinations(range(n),tau)
                 if len({v&sum(1<<i for i in inds) for v in V})==len(V))
        for x in range(1<<n):
            s,= [c for c in C if (x^c) in A]
            bar=x^s
            output=[y^z^s for y in f[bar] if ((y^z^bar)&piv)==0]
            assert output==[x]
            counts['repair_inputs']+=1

for n in (1,2):
    for R in spaces(2*n): check(R,n)
rng=Random(20261229)
for _ in range(50):
    R={rng.randrange(64)}
    for _ in range(rng.randrange(7)):
        v=rng.randrange(64); R|={x^v for x in R}
    check(R,3)

# First nonzero block partition of off-diagonal offsets.
for n in range(1,7):
    for ell in range(1,n+1):
        ends=list(range(ell,n,ell))+[n]; start=0
        specs=[]
        for end in ends:
            for u in range(1,1<<(end-start)):
                specs.append((end,u<<start))
            start=end
        for z in range(1<<n):
            hits=1+sum((z&((1<<end)-1))==v for end,v in specs)
            assert hits%2==(z==0); counts['identities']+=1
        for t in range(n+1):
            mass=prediction(n,0,n,F(1),t)+sum(prediction(n,0,n-end,F(0),t) for end,v in specs)
            assert mass>=1; counts['ladder_steps']+=1
# Larger symbolic example; tests the analytical ladder, NOT a physical certificate.
n=128; ell=4; k=1+(n//ell)*(2**ell-1); L=(4*k-1).bit_length(); g=n
assert g>=4*L
for t in range(g//2+1):
    taus=[n-end for end in range(ell,n+1,ell)]
    assert any(t-L<tau<=t for tau in taus)
    counts['ladder_steps']+=1
print(counts)
