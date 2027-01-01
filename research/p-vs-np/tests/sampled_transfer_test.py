#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Finite exact tests of the sampled positive-only decoder, not a circuit lower bound."""
from collections import Counter
from itertools import product, combinations
from fractions import Fraction
import random, time

def mul(a,b,q,mod):
    z=0
    while b:
        if b&1: z ^= a
        b >>= 1; a <<= 1
        if a&q: a ^= mod
    return z

def ev(c,x,q,mod):
    z=0
    for a in reversed(c): z=mul(z,x,q,mod)^a
    return z

def check_independence():
    q,mod=4,7
    checks=0; seeds=0
    for r in (2,3):
        counters={I:Counter() for I in combinations(range(q),r)}
        for coeff in product(range(q),repeat=2*r):
            v=[(ev(coeff[:r],x,q,mod),ev(coeff[r:],x,q,mod)) for x in range(q)]
            for I,C in counters.items(): C[tuple(v[i] for i in I)]+=1
            seeds+=1
        for C in counters.values():
            assert len(C)==q**(2*r) and set(C.values())=={1}
            checks+=len(C)
    return seeds,checks

def check_decoder():
    rng=random.Random(20270101)
    q,mod=8,11
    polys=list(product(range(q),repeat=3))
    vals={p:[ev(p,t,q,mod) for t in range(q)] for p in polys}
    chi=[[1-2*(mul(u,v,q,mod)&1) for v in range(q)] for u in range(q)]
    pairs=list(product(range(q),repeat=2))
    gram=0; scores=0; omissions=0; roots=0
    for _ in range(24):
        P=rng.choice(polys)
        # True signed label table, with a small number of sign changes.
        bits={(t,u):int(chi[u][vals[P][t]]<0) ^ (rng.randrange(8)==0) for t,u in pairs}
        S=[(ev((rng.randrange(q),1),t,q,mod),ev((0,1,1),t,q,mod)) for t in range(q)]
        # May repeat pairs; certificate positions are occurrences, not set elements.
        U=[bits[x] for x in S]
        kept=[v if rng.randrange(3) else 0 for v in U]
        omitted=sum(U)-sum(kept)
        assert all(a<=b for a,b in zip(kept,U))
        for G in polys:
            h=[chi[u][vals[G][t]] for t,u in S]
            true=sum((1-2*v)*c for v,c in zip(U,h))
            cert=sum((1-2*v)*c for v,c in zip(kept,h))
            assert abs(cert-true)<=2*omitted
            full=sum((1-2*bits[t,u])*chi[u][vals[G][t]] for t,u in pairs)
            # Exact normalized comparison, including the empirical approximation error.
            assert abs(Fraction(cert,q)-Fraction(full,q*q))<=Fraction(2*omitted,q)+abs(Fraction(true,q)-Fraction(full,q*q))
            scores+=1; omissions+=1
            agree=sum(a==b for a,b in zip(vals[P],vals[G]))
            inner=sum(chi[u][vals[P][t]]*chi[u][vals[G][t]] for t,u in pairs)
            assert inner==q*agree
            gram+=1
            if P!=G:
                assert agree<=2; roots+=1
    # Counterexample: constant zero multiplier makes all polynomials indistinguishable.
    P=(0,0,0); G=(0,1,0); S=[(t,0) for t in range(q)]
    assert vals[P][0]==vals[G][0] and vals[P][1]!=vals[G][1]
    assert all(chi[u][vals[P][t]]==chi[u][vals[G][t]] for t,u in S)
    # Nonzero anchor A=1: take G(T)=T+1, so G(1)=P(1), G(0)!=P(0).
    G=(1,1,0)
    assert vals[G][1]==vals[P][1] and vals[G][0]!=vals[P][0]
    assert all(chi[u][vals[G][t]]==1 for t,u in S)
    return scores,omissions,gram,roots

if __name__=='__main__':
    start=time.perf_counter()
    print('independence seeds, exact tuple counts:',check_independence())
    print('sample comparisons, omission bounds, Gram identities, root bounds:',check_decoder())
    print('bad seed counterexample: PASS (one anchor is insufficient without a good sample)')
    print(f'elapsed_seconds={time.perf_counter()-start:.3f}')
