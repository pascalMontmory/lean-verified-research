# SPDX-License-Identifier: Apache-2.0
from itertools import product
from collections import Counter
from fractions import Fraction
from math import prod
import random


def make(n, g, base, mates):
    # Each edge is a separate occurrence, including parallel edges.
    old = [tuple(v*g+(a^h) for v,h in base[j]) for j in range(n) for a in range(g)]
    f = [mates[j][0]*g+(a^mates[j][1]) for j in range(n) for a in range(g)]
    assert all(f[f[x]]==x and f[x]!=x for x in range(n*g))
    return old, f, [old[x]+old[f[x]] for x in range(n*g)]


def counts(edges, B):
    return Counter(v for x in B for v in edges[x])


def q(d):
    return (1-d)*(2-d)//2


def coefficient(edges, B):
    return (-1)**len(B)*prod(q(d) for d in counts(edges,B).values())


def original(edges,B):
    return (-1)**len(B)*prod((1-d)**2 for d in counts(edges,B).values())


rng = random.Random(20261230)
# Two kinds of involution: between fibers and inside a fiber, with distinct nonzero shifts.
mates = [(1,3),(0,3),(2,1),(3,2)]
checked = cancelled = translated = old_pairs = 0
for _ in range(3):
    base = [[(rng.randrange(4),rng.randrange(4)) for i in range(2)] for j in range(4)]
    old,f,new = make(4,4,base,mates)
    for mask in range(1,1<<16):
        B={j for j in range(16) if mask>>j&1}
        A=B|{f[j] for j in B}
        c=coefficient(new,B)
        checked+=1
        if 1 in counts(old,A).values():
            assert c==0
            cancelled+=1
        for h in range(4):
            Bh={(j//4)*4+((j%4)^h) for j in B}
            assert coefficient(new,Bh)==c
            translated+=1
    for j in range(16):
        if j<f[j]:
            B={j,f[j]}
            assert original(new,B)!=0
            assert all(d%2==0 for d in counts(new,B).values())
            old_pairs+=1

# Independently enumerate selections, not just the local polynomial.
# For a fixed opening mask, sum over all selected edge occurrences,
# at most one per open slot. Use explicit support and R/D multilinear expansion.
small = 0
for _ in range(32):
    old,f,new = make(2,2,[[(rng.randrange(2),rng.randrange(2))] for j in range(2)],[(0,1),(1,1)])
    nr=4
    I=[Fraction(rng.choice([-1,1])) for _ in range(4)]
    D=[Fraction(rng.choice([-2,-1,1,2]),16) for _ in range(4)]
    R=[i-d for i,d in zip(I,D)]
    raw=Fraction(0)
    for mask in range(1<<nr):
        slots=[v for v in range(nr)]+[v for v in range(nr) if mask>>v&1]
        choices=[[-1]+[j for j in range(4) for vv in new[j] if vv==v] for v in slots]
        for sel in product(*choices):
            A={j for j in sel if j>=0}
            p=sum(j>=0 for j in sel)
            raw+=(-1)**(p+len(A))*prod(D[j] if j in A else R[j] for j in range(4))
    raw/=1<<nr
    predicted=sum(coefficient(new,B)*prod(D[j] if j in B else I[j] for j in range(4))
                  for mask in range(16) for B in [{j for j in range(4) if mask>>j&1}])
    assert raw==predicted
    small+=1

# A naive choice of one representative per pair cannot be invariant for a pair
# within a translation orbit: translation by h swaps the two points.
no_sections=0
for g in [2,4,8]:
    for h in range(1,g):
        pairs=[(a,a^h) for a in range(g) if a<a^h]
        for choice in product(*pairs):
            assert {a^h for a in choice}!=set(choice)
            no_sections+=1
print(dict(supports=checked, unique_edge_annihilations=cancelled, translation_checks=translated,
           original_nonzero_pairs=old_pairs, exact_selection_sums=small, noninvariant_sections=no_sections))
# Correlated dyadic masks cannot annihilate a whole triple of identical
# edge neighborhoods; each mask has the same nonzero residue modulo 3.
triple_checks=0
for _ in range(500):
    ds=[3*rng.randrange(1,5) for j in range(5)]
    vals=[prod((1-d) for j,d in enumerate(ds) if mask>>j&1) for mask in range(32)]
    weights=[rng.randrange(-64,65) for _ in range(31)]
    bits=rng.randrange(13)
    weights.append((1<<bits)-sum(weights))
    numerator=sum(w*v for w,v in zip(weights,vals))
    assert numerator%3==(1<<bits)%3 and numerator!=0
    triple_checks+=1
# Check arithmetic in the modified conversion recursion without constructing
# astronomically large graphs. All calculations are integers.
param_checks=0
D0=1<<36
for ell in [1,2,16,128,1000]:
    p=129*ell
    # Replace 2^m by a symbolic-compatible actual power of two.
    two_m=1<<min(p,1500)
    for T in [1,2,8,16,32]:
        for b in [16,1<<21,1<<40]:
            J0=b<<T
            Gamma=131*ell*two_m*J0
            for i in range(T):
                Ji=J0>>i
                Pi=4*D0*(1<<i)*p*two_m
                t=Ji//D0
                assert (Pi-54)*(t+1)>=Gamma+2
                Gamma+=34*Ji+1
                param_checks+=1
print(dict(triple_mask_obstructions=triple_checks, parameter_checks=param_checks))
