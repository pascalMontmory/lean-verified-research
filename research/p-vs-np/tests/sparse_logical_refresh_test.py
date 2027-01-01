# SPDX-License-Identifier: Apache-2.0
"""Exact finite checks of biaffine and de Bruijn wire compilers; no solver claim."""
from collections import Counter
from itertools import product
from time import perf_counter
from random import Random
import json

MOD = {2: 0b11, 4: 0b111, 8: 0b1011, 16: 0b10011}

def mul(x, y, q):
    z = 0
    while y:
        if y & 1:
            z ^= x
        y >>= 1
        x <<= 1
        if x & q:
            x ^= MOD[q]
    return z

def check_field(q):
    D = q*q
    R = q*(q-1)
    pts = list(product(range(q), repeat=2))
    M = [[mul(x,y,q) for y in range(q)] for x in range(q)]
    inv = [None] + [next(y for y in range(1,q) if M[x][y] == 1) for x in range(1,q)]
    nb = [[a*q+(M[x][a]^y) for a in range(q)] for x,y in pts]
    ns = [set(row) for row in nb]
    assert all(len(s)==q for s in ns)
    assert all(i in ns[j] for i in range(D) for j in nb[i])
    loads = [Counter() for _ in range(3)]
    pair_count = 0
    paths = 0
    for p,(x,y) in enumerate(pts):
        for v,(a,b) in enumerate(pts):
            used = set()
            for xx in range(q):
                if xx == x:
                    continue
                yy = M[a][xx]^b
                s = M[y^yy][inv[x^xx]]
                t = y ^ M[s][x]
                u,z = s*q+t,xx*q+yy
                assert u in ns[p] and z in ns[u] and v in ns[z]
                assert (u,z) not in used
                used.add((u,z))
                for ctr,edge in zip(loads, ((p,u),(u,z),(z,v))):
                    # Consecutive slots are the independent copies of the input wire.
                    assert ctr[edge] < R
                    ctr[edge] += 1
                paths += 1
            assert len(used)==q-1
            pair_count += 1
    arcs = {(i,j) for i in range(D) for j in nb[i]}
    for ctr in loads:
        assert set(ctr)==arcs
        assert all(v==R for v in ctr.values())
    assert paths==D*D*(q-1)
    assert R*q==(q-1)*D
    independent_paths = 0
    if q <= 8:
        pairs = Counter()
        for p in range(D):
            for u in nb[p]:
                for z in nb[u]:
                    if p//q == z//q:
                        continue
                    for v in nb[z]:
                        pairs[p,v] += 1
                        independent_paths += 1
        assert len(pairs)==D*D and set(pairs.values())=={q-1}
        assert independent_paths==paths
    # Same density but no mixing: union of horizontal cliques including loops.
    block_paths = Counter()
    for x in range(q):
        for y in range(q):
            p=x*q+y
            for yy in range(q):
                v=x*q+yy
                block_paths[p,v] = q*q
    assert len(block_paths)==D*q < D*D
    assert block_paths[0,q]==0
    return dict(q=q, sites=D, pairs=pair_count, selected_paths=paths,
                independent_paths=independent_paths, stage_arc_loads=3*len(arcs),
                slot_assignments=3*paths, copies_per_stage=R, final_width_over_a=q-1)

def mm(a,b):
    return sum((sum(((a>>(2*i+k))&1)*((b>>(2*k+j))&1)
                    for k in range(2))%2)<<(2*i+j)
               for i in range(2) for j in range(2))

def check_signed_composition():
    I=0b1001
    table=[[mm(a,b) for b in range(16)] for a in range(16)]
    checked=0
    for X,Y,Z in product(range(16), repeat=3):
        ans=0
        for a,b,c in product((X,I^X),(Y,I^Y),(Z,I^Z)):
            ans ^= table[table[a][b]][c]
        assert ans==I
        checked+=1
    return checked

def check_energy():
    rng=Random(20270101)
    for _ in range(300):
        q=rng.choice((2,4,8)); D=q*q; a=rng.randrange(1,8)
        R=q*(q-1); B=a*(q-1); n=3*R
        # Any branch choice may produce a different width vector.
        rows=[[rng.randrange(a*q+1) for _ in range(4*D)] for _ in range(n)]
        peak=max(sum(x*x for x in row) for row in rows)
        total=sum(sum(col)**2 for col in zip(*rows))
        assert total<=n*n*peak
        # If peak <= C² a² q² D, the new coefficient is <=9 C².
        assert n*n*a*a*q*q*D==9*B*B*D**3
    return 300


def check_debruijn(q,m):
    D=q**m
    R=D//q
    words=list(product(range(q),repeat=m))
    index={x:i for i,x in enumerate(words)}
    arcs={(i,index[x[1:]+(a,)]) for i,x in enumerate(words) for a in range(q)}
    loads=[Counter() for _ in range(m)]
    for i,x in enumerate(words):
        for j,y in enumerate(words):
            at=x
            for t,a in enumerate(y):
                nxt=at[1:]+(a,)
                e=(index[at],index[nxt])
                assert e in arcs and loads[t][e]<R
                loads[t][e]+=1
                at=nxt
            assert at==y
    for ctr in loads:
        assert set(ctr)==arcs and all(v==R for v in ctr.values())
    assert R*q==D
    return dict(q=q,m=m,sites=D,pairs=D*D,slot_assignments=m*D*D,
                stage_arc_loads=m*len(arcs),copies_per_stage=R)

if __name__=='__main__':
    start=perf_counter()
    result={'fields':[check_field(q) for q in MOD],
            'debruijn':[check_debruijn(q,m) for q,m in ((2,2),(2,5),(2,7),(4,2),(4,3),(4,4),(8,2),(8,3),(16,2))],
            'non_disjoint_f2_compositions':check_signed_composition(),
            'energy_checks':check_energy()}
    result['seconds']=round(perf_counter()-start,3)
    print(json.dumps(result, indent=2))
