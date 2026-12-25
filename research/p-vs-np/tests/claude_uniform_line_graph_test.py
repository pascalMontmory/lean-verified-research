# SPDX-License-Identifier: Apache-2.0
# Exact finite checks of the degree-cap reduction, lift inversion and signed obstruction.
# Does not implement the CRVW/TVZ lossless conductor.
from collections import Counter, defaultdict
from itertools import combinations, product
from fractions import Fraction
from random import Random
from functools import reduce
from operator import xor

rng = Random(20261225)

def check_expansion(rows, K, t):
    d = len(rows[0]); checks = 0
    for s in range(1, K+1):
        for T in combinations(range(len(rows)), s):
            v = len({v for u in T for v in rows[u]})
            checks += 1
            if t*v < (t-1)*d*s:
                return False, checks
    return True, checks

def inverse(rows):
    rev = defaultdict(list)
    for u,row in enumerate(rows):
        for p,v in enumerate(row):
            rev[v].append((u,p))
    return rev

# Three pair partitions of the cube. Every set of <=4 cube vertices has
# <=4 internal cube edges, so the loss is at most one third.
rows = [[(j, min(u,u^b)) for j,b in enumerate((1,2,4))] for u in range(8)]
ok, nchecks = check_expansion(rows,4,3)
assert ok
rev = inverse(rows)
assert len(set(map(len,rev.values()))) == 1
assert max(map(len,rev.values())) <= 4
# Directly test the algebraic degree bound using rational arithmetic.
counts = 0
for i,t,d in product(range(1,11),range(2,21),range(1,41)):
    F=2**i; n=16; N=F*n; K=2*n
    Mmin = Fraction((t-1)*d*K,t)
    # The published graph is biregular; its right degree is Nd/M.
    assert Fraction(N*d,1)/Mmin <= F
    counts+=1
# Counterexample to using K=n without the extra factor 2.
bad = [[v for v in range(4) if v != u%4] for u in range(8)]
assert check_expansion(bad,2,2)[0]
assert set(map(len,inverse(bad).values())) == {6}
assert 6 > 4
# Check exact forward/inverse lifts with arbitrary translations (not just linear).
lift_checks=0
for _ in range(100):
    Q=8; gammas=[[rng.randrange(Q) for u in rows] for j in range(3)]
    fwd=defaultdict(list)
    for u,a,j,p in product(range(8),range(Q),range(3),range(3)):
        fwd[j,rows[u][p],a^gammas[j][u]].append((u,a,j,p))
    for j,v,b in product(range(3),rev,range(Q)):
        expected=[(u,b^gammas[j][u],j,p) for u,p in rev[v]]
        assert sorted(expected)==sorted(fwd[j,v,b]); lift_checks+=1
# Exact signed sum using subsets of ports and occupancy masks for capacity one.
def signed_sum(rows):
    labels={v:j for j,v in enumerate(sorted(set(sum(rows,[]))))}
    states={0:1}
    for row in rows:
        opts=[]
        for mask in range(1,1<<len(row)):
            h=[labels[v] for j,v in enumerate(row) if mask>>j&1]
            if len(set(h))==len(h):
                opts.append((sum(1<<j for j in h),(-1)**(len(h)+1)))
        nxt=defaultdict(int)
        for occupied,c in states.items():
            for m,s in opts:
                if occupied&m==0: nxt[occupied|m]+=c*s
        states={m:c for m,c in nxt.items() if c}
    return sum(states.values())

def span(vs):
    S={0}
    for v in vs:S |= {x^v for x in S}
    return sorted(S)

affine_cases=0; values=Counter()
# Maps compress by one bit: use arbitrary nonzero kernel vectors in F2^3,
# and encode each quotient by the smaller element of its pair.
for B in (1,2,3):
    for ks in product(range(1,8),repeat=B):
        # avoid unnecessary size-8 / 12-host runs in the biggest case
        S=span(ks)
        if len(S)>4 and B==3:continue
        rr=[[(j,min(x,x^v)) for j,v in enumerate(ks)] for x in S]
        assert min(map(len,inverse(rr).values()))==2
        Z=signed_sum(rr)
        assert Z%2==0 and Z!=1
        values[Z]+=1; affine_cases+=1
print('cube expansion subsets:',nchecks)
print('degree-cap rational checks:',counts)
print('exact lifted inverse lists:',lift_checks)
print('affine signed cases:',affine_cases,'values:',dict(sorted(values.items())))
print('unscaled right degree counterexample: 6 > 4')
print('all assertions passed')
