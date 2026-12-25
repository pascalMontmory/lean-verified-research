# SPDX-License-Identifier: Apache-2.0
"""Exact checks for polynomial-shift congestion in invariant signed selection."""
from collections import Counter
from itertools import product, combinations
from random import Random

MOD = {3:0b1011, 4:0b10011, 5:0b100101, 6:0b1000011,
       7:0b10000011, 8:0x11b}

def mul(a,b,k):
    z=0
    while b:
        if b&1: z ^= a
        b >>= 1; a <<= 1
        if a>>k: a ^= MOD[k]
    return z

def pw(a,j,k):
    z=1
    for _ in range(j): z=mul(z,a,k)
    return z

def pair(a,b,k): return mul(a,b,k)>>(k-1)

def xor(xs):
    z=0
    for x in xs: z ^= x
    return z

def orth(k,ell):
    return [a for a in range(1<<k) if not any(pair(1<<j,a,k) for j in range(ell))]

def shift(coeff,t,k):
    return xor(mul(x,pw(t,j,k),k) for j,x in enumerate(coeff))

def rectangular_checks():
    rng=Random(20261225); cases=assignments=0
    for k in range(3,9):
        Q=1<<k
        # Validate the chosen field via inverse existence.
        for a in range(1,Q): assert len({mul(a,b,k) for b in range(Q)})==Q
        for _ in range(50):
            e=rng.randint(1,k); ell=rng.randint(1,k); h=rng.randint(1,3)
            slopes=rng.sample(range(1<<e),rng.randint(2,min(1<<e,6)))
            H=orth(k,ell); assert len(H)==Q>>ell
            H=set(H); rows=[tuple(rng.randrange(Q) for _ in range(h+1)) for _ in range(80)]
            cs=[rng.randrange(Q) for _ in slopes]
            widths=[min(k,ell+j*(e-1)) for j in range(1,h+1)]
            def signature(row):
                return tuple(pair(1<<r,row[j],k) for j,w in enumerate(widths,1) for r in range(w))
            sigs=Counter(map(signature,rows)); sig,count=sigs.most_common(1)[0]
            assert count*(1<<sum(widths))>=len(rows)
            ref=next(row for row in rows if signature(row)==sig)
            lists=[{a^shift((0,)+ref[1:],t,k)^c for a in H} for t,c in zip(slopes,cs)]
            total=0
            for row in rows:
                if signature(row)!=sig: continue
                for a in H:
                    site=a^row[0]
                    for t,c,R in zip(slopes,cs,lists):
                        assert site^shift(row,t,k)^c in R
                        assignments+=1
                    total+=1
            assert total==count*len(H)
            cases+=1
    return cases,assignments

def independence_checks():
    # Full evaluation distribution, including the independent constant a.
    k=3; Q=1<<k; d=5; tests=0
    for h in (1,2,3):
        for js in combinations(range(d),h+1):
            outputs=Counter(tuple(shift(co,t,k) for t in js)
                            for co in product(range(Q),repeat=h+1))
            assert len(outputs)==Q**(h+1) and set(outputs.values())=={1}
            tests+=1
    return tests

def capacity_example():
    # Miniature graph: d disjoint copies, one option per row per copy;
    # each copy has n hosts, each of indegree F. Not the expansion graph
    # of the preceding note; the obstruction applies regardless of edges.
    k=8; Q=1<<k; n=2*Q; d=A=3; e=2; ell=6; i=15; F=1<<i
    H=orth(k,ell); r=len(H); L=F*n; assert r==4
    assert F>16*A*(1<<min(k,ell+e-1)) and (1<<ell)>=16*A
    nr=16*A*n+1; assert nr<=L//Q
    shifts=[7,11,51]; hostset=set(); active=0
    for m in range(nr):
        u=m*Q # x_1(u)=u mod Q=0
        for a in H:
            for j in range(d):
                hostset.add((j,(u//Q)%n,a^shifts[j]))
            active+=1
    assert active==nr*r and active<=2*n*Q
    assert len(hostset)==A*n*r
    assert active>16*len(hostset) # M=1; max capacity 16
    return active,len(hostset),16*len(hostset)

def parameter_checks():
    checks=0
    for i in range(128,10001):
        A=(16*i+1)*i*(i+4)**2; e=(i+3).bit_length()
        ell=(16*A-1).bit_length()
        # log2(16 A) + ell + e -1 < i; enough for every k >= ell.
        assert (16*A) << (ell+e-1) < 1<<i
        checks+=1
    i=128; A=(16*i+1)*i*(i+4)**2
    return checks,(i,A,(16*A-1).bit_length(),(i+3).bit_length())

if __name__=='__main__':
    print('rectangles, memberships:',rectangular_checks())
    print('independence tests:',independence_checks())
    print('active nodes, reachable hosts, total capacity:',capacity_example())
    print('parameter checks, example (i,A,ell,e):',parameter_checks())
