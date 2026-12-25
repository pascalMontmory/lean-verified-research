# SPDX-License-Identifier: Apache-2.0
"""Finite exact tests of scaled host budget; not an implementation of TUZ."""
from itertools import combinations, product
from random import Random
from fractions import Fraction

rng = Random(20261225)

def ceil_log2(x):
    assert x >= 1
    return (x - 1).bit_length()

# Modulo Q compression of weak disperser output, with arbitrary subsets.
projection = 0
for Q in (2, 4, 8, 16):
    for W in range(1, 25):
        for _ in range(30):
            T = rng.sample(range(W), rng.randrange((W+1)//2, W+1))
            assert 4*len({x % Q for x in T}) >= min(Q, W)
            projection += 1

# Toy weak disperser: 2 different rows have >= 4 images in union.
# Parameters miniature (n=1, Q=16, L=8, K=2), not asymptotic n=2Q.
Q, n, B, K, L = 16, 1, 2, 2, 8
maps = (lambda u: 0, lambda u: u, lambda u: u ^ 8)
for S in combinations(range(L), K):
    assert len({g(u) for u in S for g in maps[1:]}) >= Q//4
rectangles = 0
for lists in product(range(Q), repeat=3):  # r=1 < Q/(4B)
    X = sum(all((a ^ g(u)) == z for g,z in zip(maps,lists))
            for u in range(L) for a in range(Q))
    assert X <= (K-1) and X < B*n
    rectangles += 1

# Each copy has one line host, with one port per row (b_line=1).
# It satisfies |N(S)| >= (1-1/t)b_line min(|S|, Bn), t=2.
# Capacity=16, weights <=8, total <=32; all sites are distinguished.
def targets(v):
    u,a = v
    return tuple((j,a ^ g(u)) for j,g in enumerate(maps))

def incident(S):
    loads = {}
    for v,w in S:
        for p in targets(v):
            loads[p] = loads.get(p,0) + w
    return loads

def signed_sum(S, cap=16):
    loads = {}
    def go(i):
        if i == len(S):
            return 1
        v,w = S[i]
        dest = targets(v)
        z=0
        for mask in range(1,8):
            p=[dest[j] for j in range(3) if (mask>>j)&1]
            if any(loads.get(q,0)+w>cap for q in p):
                continue
            for q in p: loads[q]=loads.get(q,0)+w
            z += (-1)**(len(p)+1)*go(i+1)
            for q in p: loads[q]-=w
        return z
    return go(0)

weighted = overloaded = subsets = 0
for trial in range(180):
    s=rng.randrange(1,6)
    a=rng.randrange(Q)
    if trial%2==0:
        V=[(u,a) for u in rng.sample(range(L),s)]
    else:
        V=rng.sample(list(product(range(L),range(Q))),s)
    weights=[rng.randrange(1,9) for _ in V]
    while sum(weights)>32:
        j=max(range(s),key=lambda j:weights[j]); weights[j]-=1
    S=list(zip(V,weights))
    for l in range(1,s+1):
        for T in combinations(S,l):
            inc=incident(T)
            assert min(inc.values())<=16
            subsets+=1
    if max(incident(S).values())>16: overloaded+=1
    assert signed_sum(S)==1
    weighted+=1
assert overloaded>0

# Weak coverage at full alphabet alone cannot give original rectangular criterion.
# All 8 cosets of H, |H|=Q/8, and a common anchor H.
Q=16; H={0,1}; L=2*Q*Q
G=[lambda u,j=j: (u&1) ^ (2*j) for j in range(8)]
for u in range(L):
    assert len({g(u) for g in G})==Q//2  # weak half-coverage for every nonempty S
X=sum(all((a^g(u)) in {2*j,2*j+1} for j,g in enumerate(G))
      for u in range(L) for a in H)
assert X==L*len(H) and X//(2*Q*len(H))==Q

# Naive parallel cloning: two unit left vertices each adjacent to all h hosts.
# Capacity 1: choices must be disjoint; explicit signed enumeration.
cloning=0
for h in range(2,11):
    total=0
    for a in range(1,1<<h):
        free=((1<<h)-1)^a
        b=free
        while b:
            total+=(-1)**(a.bit_count()+b.bit_count())
            b=(b-1)&free
    assert total==1+(-1)**h and total!=1
    cloning+=1

# Illustrative polynomial disperser parameters; exact accounting only.
recurrences=0
for k in range(128,4097,16):
    for e in (1,2,4):
        d=k**e; loss=3*ceil_log2(2*k+1)
        bscale=ceil_log2(d)+loss
        if bscale>=k: continue
        i0=k-bscale; bline=k*(i0+4); ports=bline*(d+1)
        A=(16*k+1)*ports*(1<<bscale)
        i=ceil_log2(A); i1=i
        if i>=k: continue
        F_exp=i0; P=ports; C=Fraction(8*k,k-1); tail=0
        while i>=64:
            tail+=i; F_exp+=i; P*=i*(i+4)**2; C*=Fraction(i,i-1)
            i_new=ceil_log2((16*i+1)*i*(i+4)**2)
            assert i_new<=i//2
            i=i_new
        tail+=i; F_exp+=i; P*=2*(i+4)**2; C*=2
        assert tail<=2*i1 and F_exp<=k+2*i1 and C<32
        assert (16*2+1)*2*(i+4)**2<=296274
        recurrences+=1
print(dict(projection=projection, rectangles=rectangles, weighted=weighted,
           overloaded=overloaded, subsets=subsets, weak_counterexample=X,
           cloning=cloning, recurrences=recurrences))
print('all assertions passed')
