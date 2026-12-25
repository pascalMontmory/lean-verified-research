# SPDX-License-Identifier: Apache-2.0
# Exact finite checks of completion, not an implementation of GUV.
from fractions import Fraction as F
from random import Random
from itertools import combinations
from collections import Counter

rng = Random(20261225)

def mul(a,b,m,p):
    z=0
    while b:
        if b&1: z ^= a
        b >>= 1
        a <<= 1
        if a >> m: a ^= p
    return z

def poly_value(v,x,m,p):
    z=0
    for j in range(v.bit_length()-1,-1,-1):
        z=mul(z,x,m,p)^((v>>j)&1)
    return z

# GF(128), irreducible x^7+x+1. Check all nonzero input differences.
assert len({mul(2,x,7,131) for x in range(128)})==128
assert all(len({mul(a,b,7,131) for b in range(128)})==128 for a in range(1,128))
hash_checks=0
for N in range(3,7):
    c=3
    for v in range(1,1<<N):
        roots=sum(poly_value(v,x,7,131)==0 for x in range(128))
        assert roots<=N-1
        prob=F(128+roots,256)**c
        assert prob<=F(5,4*(1<<c))
        hash_checks+=1

# Miniature sources on k+1 bits; full multiplier hashes are pairwise uniform.
# Artificial balanced/near-balanced prefix tables test only the completion lemma.
fields={5:37,6:67,7:131,8:283,9:529}
completion_checks=0
for k in range(4,9):
    Q=1<<k; c=3; P=Q>>c; N=k+1; p=fields[N]; V=1<<N
    assert all(len({mul(a,b,N,p) for b in range(V)})==V for a in (1,2,3,V-1))
    for trial in range(5):
        S=rng.sample(range(V),Q//2)
        prefixes=[]
        for j in range(8):
            v=[y for y in range(P) for _ in range(4)]
            rng.shuffle(v)
            if j==0 and P>=2: v[v.index(0)]=1
            prefixes.append(v)
        deficit=sum(sum(max(0,4-Counter(v)[y]) for y in range(P)) for v in prefixes)
        assert F(deficit,8*len(S))<=F(1,64)
        good=sum(sum(Counter(v)[y]>=3 for y in range(P)) for v in prefixes)
        assert F(good,8*P)>=F(15,16)
        total=0
        for h in range(V):
            suffix=[mul(h,u,N,p)&7 for u in S]
            for v in prefixes:
                total+=len(set(zip(v,suffix)))
        assert F(total,8*V)>=F(2205*Q,8192)>F(Q,4)
        completion_checks+=1

# Check support property exhaustively on 12 lines, Q=16, all 32 multiplier copies.
Q=16; U=list(range(12)); copies=[[0]*len(U)]+[[mul(h,u,5,37)&15 for u in U] for h in range(32)]
support_checks=0
for S in combinations(U,Q//2):
    assert max(len({g[u] for u in S}) for g in copies)>Q//4
    support_checks+=1
rectangle_checks=0
for _ in range(100):
    r=rng.randrange(1,4); a=rng.randrange(Q); S=rng.sample(U,r)
    R=[]
    for g in copies:
        T={a^g[u] for u in S}
        T.update(rng.sample([x for x in range(Q) if x not in T],r-len(T)))
        R.append(T)
    X=sum(all((a0^g[u]) in T for g,T in zip(copies,R)) for a0 in range(Q) for u in U)
    assert X<=(Q//2-1)*len(R[0]) and X>=r
    rectangle_checks+=1

# Full saturated line domains: fixed suffix fails for arbitrary prefixes.
fixed=[]
for k in (5,6,7):
    Q=1<<k; L=2*Q*Q; n=2*Q; r=Q//8
    U0=[u for u in range(L) if u&7==0]
    R0=list(range(0,Q,8))
    # Prefix functions may vary; all suffixes remain zero on U0.
    X=sum(all(((a^(((u*j)%(Q//8))<<3))&7)==0 for j in range(1,5)) for u in U0 for a in R0)
    assert X==L*r//8 and X>=n*r
    fixed.append((k,X,n*r))
print('hash checks:',hash_checks)
print('completion checks:',completion_checks)
print('support checks:',support_checks)
print('rectangle checks:',rectangle_checks)
print('fixed suffix counterexamples:',fixed)
