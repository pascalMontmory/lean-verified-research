"""Finite exact tests of polynomial-clock parity and waiting reachability.
Miniature deterministic transition graphs, not Gajesh's complete tape machine.
"""
from random import Random
from itertools import product
from math import prod
from time import perf_counter
rng=Random(20270101)

def run(f, start, accept, bound):
    seen=set()
    for t in range(bound+1):
        if start==accept: return 1
        if start in seen or f[start]==-1: return 0
        seen.add(start); start=f[start]
    return 0

def squared(f, start, accept, exponent):
    # Reachability in <=2**exponent edges, via equality/waiting.
    rows=[(1<<i) | (1<<j if j>=0 else 0) for i,j in enumerate(f)]
    for _ in range(exponent):
        old=rows; rows=[]
        for mask in old:
            val=0
            while mask:
                bit=mask & -mask; mask-=bit; val |= old[bit.bit_length()-1]
            rows.append(val)
    return (rows[start]>>accept)&1

start=perf_counter(); comparisons=jobs=products=0
for _ in range(400):
    h=rng.randrange(0,6); size=rng.randrange(2,13); accept=size-1
    # h-bit choices determine a deterministic transition table.
    transitions=[]
    for y in range(1<<h):
        f=[rng.randrange(-1,size) for i in range(size-1)]+[-1]
        transitions.append(f)
    for e in [0,1,2,3,4,12,100]:
        a=[run(f,0,accept,1<<e) for f in transitions]
        b=[squared(f,0,accept,e) for f in transitions]
        assert a==b
        comparisons+=len(a); jobs+=1
        # Exactly one zero-padding extension per assignment; free padding
        # would make every count even when there is at least one free bit.
        pad=3
        assert sum(a)==sum(a[y>>pad] for y in range(1<<(h+pad)) if y&((1<<pad)-1)==0)
        assert (sum(a)*(1<<pad))%2==0
for _ in range(400):
    lists=[[rng.randrange(2) for _ in range(1<<rng.randrange(0,4))] for _ in range(rng.randrange(0,5))]
    a=sum(prod(z) for z in product(*lists))
    b=prod(map(sum,lists))
    assert a==b and a%2==prod(sum(z)%2 for z in lists)
    products+=1
# explicit boundary and failure: accepting chain of length 5 needs >=5 steps
f=[1,2,3,4,5,-1]
assert not squared(f,0,5,2) and squared(f,0,5,3)
# self-loop cannot accept no matter how many waiting edges are allowed
assert not squared([0,-1],0,1,100)
# existence and parity disagree for two accepting choices
assert any([1,1]) and sum([1,1])%2==0
print(f'comparaisons transitionnelles={comparisons}; jobs={jobs}; produits={products}; 3 contre-exemples/limites vérifiés; temps={perf_counter()-start:.3f}s')
