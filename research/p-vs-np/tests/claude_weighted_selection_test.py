# SPDX-License-Identifier: Apache-2.0
"""Finite exact tests of weighted signed selection and one-shot rehosting."""
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random
from math import prod

rng = Random(20261225)

def signed_count(adj, weights, cap):
    """Integer signed sum, using DP over selected incoming loads."""
    R = 1 + max((v for row in adj for v in row), default=-1)
    dp = {(0,) * R: 1}
    for row, w in zip(adj, weights):
        opts = []
        for mask in range(1, 1 << len(row)):
            loads = [0] * R
            for j, v in enumerate(row):
                if mask >> j & 1:
                    loads[v] += w
            opts.append((loads, (-1) ** (mask.bit_count() + 1)))
        new = defaultdict(int)
        for a, val in dp.items():
            for b, sign in opts:
                c = tuple(x + y for x, y in zip(a, b))
                if max(c, default=0) <= cap:
                    new[c] += val * sign
        dp = {a: v for a, v in new.items() if v}
    return sum(dp.values())

def peel(adj, weights, cap):
    """Remove a vertex incident to a bucket whose full remaining load is safe."""
    loads = Counter()
    for row, w in zip(adj, weights):
        for v in row:
            loads[v] += w
    remaining = set(range(len(adj)))
    while remaining:
        u = next((u for u in remaining if any(loads[v] <= cap for v in adj[u])), None)
        if u is None:
            return False
        remaining.remove(u)
        for v in adj[u]:
            loads[v] -= weights[u]
    return True

# Hall matching alone does not ensure the signed sum equals one.
assert signed_count([[0, 1], [0, 1]], [1, 1], 1) == 2
assert signed_count([[0], [0], [0]], [1, 1, 1], 3) == 1
assert signed_count([[0, 0]], [2], 2) == 2  # parallel options are counted separately

# Exhaustive small weighted peeling / exact signed count, including zero loads.
counts = Counter()
for flat in product(range(3), repeat=6):
    adj = [flat[2*u:2*u+2] for u in range(3)]
    for w in product(range(3), repeat=3):
        z = signed_count(adj, w, 2)
        if peel(adj, w, 2):
            assert z == 1
            counts['weighted_signed_identities'] += 1
        elif z != 1:
            counts['nonpeelable_counterexamples'] += 1
        else:
            counts['nonpeelable_still_one'] += 1

# Test base expansion and splitting of right buckets, without floating point.
for n in range(2, 6):
    for i in range(3):
        L, b, R = (1 << i) * n, i + 5, 8 * (i + 5) * n
        adj = [[rng.randrange(R) for _ in range(b)] for _ in range(L)]
        for s in range(1, min(n,L)+1):
            for A in combinations(range(L), s):
                assert 2*len({v for u in A for v in adj[u]}) >= b*s
                counts['base_expansion_subsets'] += 1
        seen = Counter()
        split = []
        for row in adj:
            nr = []
            for v in row:
                nr.append((v, seen[v] // (1 << i)))
                seen[v] += 1
            split.append(nr)
        c = Counter(v for row in split for v in row)
        assert len(c) <= 9*b*n and max(c.values()) <= 1 << i
        counts['split_graphs'] += 1

# Shift lemma: all singleton row tuples for Q=8 (all nonempty sets < Q/4).
for i in range(5):
    Q, n, d = 8, 16, i+4
    L = (1 << i)*n
    shift = [[rng.randrange(Q) for _ in range(d)] for _ in range(L)]
    signatures = Counter(tuple(a ^ g for g in row) for row in shift for a in range(Q))
    assert max(signatures.values()) < n
    counts['singleton_row_tuples'] += Q**d # absent tuples have count zero
    counts['occupied_row_tuples'] += len(signatures)
# Sample row sets of sizes 1..3 for Q=16, including tuples conditioned on a point.
for i in range(4):
    Q,n,d = 16,32,i+4
    L=(1<<i)*n
    shift=[[rng.randrange(Q) for _ in range(d)] for _ in range(L)]
    for t in range(200):
        u,a=rng.randrange(L),rng.randrange(Q)
        rows=[]
        for j in range(d):
            r=rng.randrange(1,4)
            if t%2:
                p=a^shift[u][j]
                rows.append({p,*rng.sample([x for x in range(Q) if x!=p],r-1)})
            else:
                rows.append(set(rng.sample(range(Q),r)))
        eligible=sum(all((a^g) in R for g,R in zip(gs,rows)) for gs in shift for a in range(Q))
        assert eligible < n*max(map(len,rows))
        counts['sampled_shift_tuples']+=1

# Full miniature weighted rehosting: explicit contraction over original wire bits,
# and each possible selection's regrouped tensor product.  Inactive expanded
# wires have load 0 and exactly one assignment.
for _ in range(100):
    edges=[(0,1),(1,2),(2,0)]
    adj=[[0,1],[1,2],[0,2]]
    w=[2,2,2]; cap=4
    assert peel(adj,w,cap)
    tables=[[rng.randrange(-2,3) for _ in range(4)] for _ in range(3)]
    def tensor_values(z):
        return [tables[u][2*z[(u-1)%3]+z[u]] for u in range(3)]
    original=sum(prod(tensor_values(z)) for z in product(range(2),repeat=3))
    total=0
    for masks in product(range(1,4),repeat=3):
        selected=[[v for j,v in enumerate(row) if mask>>j&1] for row,mask in zip(adj,masks)]
        occ=Counter(v for row in selected for v in row for _ in range(2))
        if max(occ.values())>cap:
            continue
        hosts=[row[0] for row in selected]
        actual=Counter(hosts[u] for e in edges for u in e)
        assert max(actual.values())<=cap
        val=0
        for z in product(range(2),repeat=3):
            # one active copy per original edge; all other copies use the unique zero-load symbol
            expanded={(e,a,b):z[e] if (a,b)==(hosts[u],hosts[v]) else 0
                      for e,(u,v) in enumerate(edges) for a in adj[u] for b in adj[v]}
            active=[expanded[e,hosts[u],hosts[v]] for e,(u,v) in enumerate(edges)]
            tensors=tensor_values(active)
            grouped=[prod(tensors[u] for u in range(3) if hosts[u]==v) for v in range(3)]
            val+=prod(grouped)
        assert val==original
        counts['rehosting_contractions']+=1
        total+=(-1)**sum(mask.bit_count()+1 for mask in masks)*val
    assert total==original
    counts['signed_tensor_contractions']+=1
for k,v in counts.items(): print(k,v)
print('OK')
