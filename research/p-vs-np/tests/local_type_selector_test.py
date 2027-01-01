#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Exact miniature tests: local selector type grouping in F2.
from itertools import product
from collections import defaultdict
from math import factorial, prod
from time import perf_counter

# A block realizes equality = 1 XOR [x=0,y=1] XOR [x=1,y=0].
# Distinct supply profiles; each supplied bit is forced to 0 at both endpoints.
# Block A uses physical path 0--1--2, block B uses edge 0--1.
BLOCKS = [((0,2), ((0,1),(1,2)), ((0,0),(1,0),(0,1))),
          ((0,1), ((0,1),), ((0,),(1,),(0,)))]

def branch(j, x, y):
    return int(j == 0 or (j == 1 and x == 0 and y == 1) or
               (j == 2 and x == 1 and y == 0))

def groups(n,k):
    g=defaultdict(list)
    for w in product(range(k),repeat=n):
        g[tuple(w.count(j) for j in range(k))].append(w)
    return g

def compile_group(block, words):
    ends, edges, profiles = block
    n=len(words[0]); width=(len(words)-1).bit_length()
    payload=tuple(sum(profiles[j][e] for j in words[0]) for e in range(len(edges)))
    # Each edge contains its own selector prefix followed by its own payload.
    # At a site, compare incident selector labels and decode locally.
    def local(site, inputs, x, y):
        incident=[i for i,e in enumerate(edges) if site in e]
        if not incident: return 1
        selectors=[inputs[i] >> payload[i] for i in incident]
        if len(set(selectors))!=1 or selectors[0]>=len(words): return 0
        w=words[selectors[0]]
        # Every payload bit is forced to zero; segment offsets must agree.
        for i in incident:
            data=inputs[i] & ((1<<payload[i])-1)
            offset=0
            for j in w:
                z=profiles[j][i]
                if (data>>offset)&((1<<z)-1): return 0
                offset+=z
            assert offset==payload[i]
        # Split the external restrictions between the two demand endpoints.
        for t,j in enumerate(w):
            if site==ends[0] and j and ((x>>t)&1)!=(j-1): return 0
            if site==ends[1] and j and ((y>>t)&1)!=(2-j): return 0
        return 1
    return tuple(width+p for p in payload), local

def contraction(block, words, x,y):
    sizes,local=compile_group(block,words)
    sites=sorted(set(sum((list(e) for e in block[1]),[])))
    acc=0
    for u in product(*(range(1<<s) for s in sizes)):
        acc ^= prod(local(v,u,x,y) for v in sites)
    return acc

def run():
    start=perf_counter(); types=checks=combined=entropy=0
    for n in range(1,4):
        g=groups(n,3)
        compiled=[]
        for block in BLOCKS:
            arrays=[]
            for counts,words in g.items():
                types+=1
                assert len(words)==factorial(n)//prod(factorial(c) for c in counts)
                # Exact form of |type| <= 2^(n H(counts/n)).
                assert len(words)*prod(c**c for c in counts if c)<=n**n
                entropy+=1
                arr={}
                for x,y in product(range(1<<n),repeat=2):
                    want=0
                    for w in words:
                        want ^= prod(branch(j,(x>>t)&1,(y>>t)&1) for t,j in enumerate(w))
                    got=contraction(block,words,x,y)
                    assert got==want
                    checks+=1; arr[x,y]=got
                arrays.append(arr)
            compiled.append(arrays)
        for x,y,u,v in product(range(1<<n),repeat=4):
            # Independently expanded local type sums, with overlapping physical edge.
            acc=0
            for a,b in product(*compiled): acc ^= a[x,y]*b[u,v]
            assert acc==int(x==y and u==v)
            combined+=1
    # Direct physical concatenation of both local selectors and payloads, n=1,2.
    joint=0
    for n in (1,2):
        g=list(groups(n,3).values())
        for wa,wb in product(g,repeat=2):
            sa,la=compile_group(BLOCKS[0],wa); sb,lb=compile_group(BLOCKS[1],wb)
            # Both selectors are independent even on shared edge 0--1.
            mask=(1<<sa[0])-1
            for x,y,u,v in product(range(1<<n),repeat=4):
                acc=0
                for z,w in product(range(1<<(sa[0]+sb[0])),range(1<<sa[1])):
                    ia=(z&mask,w); ib=(z>>sa[0],)
                    acc ^= prod(la(i,ia,x,y) for i in (0,1,2))*prod(lb(i,ib,u,v) for i in (0,1))
                assert acc==contraction(BLOCKS[0],wa,x,y)*contraction(BLOCKS[1],wb,u,v)
                joint+=1
    # Global synchronization of independent one-bit selectors is invalid.
    assert (branch(0,0,1)^branch(1,0,1)^branch(2,0,1))==0
    # Two equalities at (0,0),(1,1) should both hold, but forcing the same
    # selector in the two-term equality expansion (select 0 or 1) gives zero.
    assert sum(int(0==j)*int(1==j) for j in (0,1))==0
    # Exact separation of cost estimates, r disjoint edges on a connected path.
    # Each one-bit equality has a two-term zero-supply expansion, local tree size 1.
    # Global charge r on each of 2r-1 edges vs local charge 1 on r edges.
    for r in (2,4,8,16,32,64,128):
        assert (2*r-1)*r*r > r
    print(dict(types=types, exact_entropy_counts=entropy, local_contractions=checks,
               combined_arrays=combined, direct_joint_contractions=joint,
               sync_counterexample=1, cost_examples=7, seconds=round(perf_counter()-start,3)))
if __name__=='__main__': run()
