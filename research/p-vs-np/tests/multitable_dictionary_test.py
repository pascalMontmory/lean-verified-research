#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Finite checks for the one-address dictionary obstruction; not a circuit lower-bound proof."""
from itertools import product
import random
from collections import defaultdict


def basis(rows):
    pivots = {}
    for row in rows:
        while row:
            j = row.bit_length() - 1
            if j in pivots:
                row ^= pivots[j]
            else:
                pivots[j] = row
                break
    return list(pivots.values())


def incidence(x, m):
    return sum(1 << (i*m + a) for i,a in enumerate(x))


def check_decoder(points, m, labels, B):
    groups = defaultdict(list)
    for v,l in zip(points, labels):
        if l >= 0:
            groups[l].append(v)
    differences = [a ^ g[0] for g in groups.values() for a in g[1:]]
    bs = basis(differences)
    d = len(bs)
    # The support bound uses a basis selected FROM the original sparse rows,
    # not the row-reduced vectors (which could be dense).
    orig = []
    for a in differences:
        if len(basis(orig+[a])) > len(orig):
            orig.append(a)
    support = 0
    for a in orig:
        support |= a
    r = points[0].bit_count()
    D = sum(len(g) for g in groups.values())
    outside = sum(not (a & support) for g in groups.values() for a in g)
    assert outside <= len(groups) <= B
    assert support.bit_count() <= 2*r*d
    assert D <= B + 2*r*d*m**(r-1)
    return differences,d

# All partial two-label maps on the eight points; exact number of admissible
# table tuples checked by exhaustive enumeration, not only an inequality.
points = [incidence(x,2) for x in product(range(2),repeat=3)]
count=0
for labels in product(range(-1,2),repeat=len(points)):
    diffs,d=check_decoder(points,2,labels,2)
    actual=sum(all((a & T).bit_count()%2==0 for a in diffs) for T in range(64))
    assert actual==2**(6-d)
    count+=1
print('exhaustive_partial_decoders',count)
# For all residual subsets of the eight points, and all prescribed Boolean
# outputs on those subsets, check number of compatible table tuples.
residual=0
for subset in range(256):
    ids=[i for i in range(8) if subset>>i&1]
    rows=[points[i] for i in ids]
    d=len(basis(rows))
    assert len(rows)<=d*2**2
    counts=[0]*(1<<len(rows))
    for T in range(64):
        out=sum(((a&T).bit_count()%2)<<j for j,a in enumerate(rows))
        counts[out]+=1
    assert sum(c>0 for c in counts)==2**d
    for c in counts:
        assert c in (0,2**(6-d))
        residual+=1
print('exhaustive_residual_patterns',residual)
# Random larger partial decoders, checking the same deterministic bound.
rng=random.Random(30122026)
for i in range(1000):
    m,r,B=4,3,rng.randrange(1,17)
    pts=[incidence(x,m) for x in product(range(m),repeat=r)]
    labs=[rng.randrange(-1,B) for _ in pts]
    check_decoder(pts,m,labs,B)
print('random_decoder_bounds',1000)
# Exact batch lookup: sort all table records and all jobs by (table,address),
# with entries first at equal key. Verify XOR composition and neutral rejects.
# Python sort tests the semantics, not the asymptotic comparator count.
checked=0
for _ in range(500):
    r,m=5,16
    tables=[[rng.randrange(2) for _ in range(m)] for _ in range(r)]
    jobs=[tuple(rng.randrange(m) for _ in range(r)) for _ in range(rng.randrange(1,65))]
    records=[(i,a,0,-1,tables[i][a]) for i in range(r) for a in range(m)]
    records += [(i,a,1,j,0) for j,x in enumerate(jobs) for i,a in enumerate(x)]
    got=[0]*len(jobs)
    key=None; val=None
    for i,a,typ,j,v in sorted(records):
        if typ==0:
            key,val=(i,a),v
        else:
            assert key==(i,a)
            got[j]^=val
    assert got==[sum(tables[i][a] for i,a in enumerate(x))%2 for x in jobs]
    checked+=len(jobs)
print('batched_query_outputs',checked)
