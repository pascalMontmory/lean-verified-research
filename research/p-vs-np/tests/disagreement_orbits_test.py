# SPDX-License-Identifier: Apache-2.0
"""Exact tests of the component-exchange quotient for the two-replica correction."""
from itertools import product, combinations
from collections import defaultdict
from random import Random


def components(mask, scopes):
    pending = {i for S in scopes for i in S if mask >> i & 1}
    out = []
    while pending:
        C = {min(pending)}
        while True:
            bigger = C | {i for S in scopes if C.intersection(S) for i in S if mask >> i & 1}
            if bigger == C:
                break
            C = bigger
        out.append(sum(1 << i for i in C))
        pending -= C
    return out


def value(x, factors):
    v = 1
    for S, table in factors:
        v *= table[sum(((x >> i) & 1) << j for j, i in enumerate(S))]
    return v


def verify(m, factors, precisions):
    scopes = [S for S, _ in factors]
    assert set().union(*map(set, scopes)) == set(range(m))
    F = [value(x, factors) for x in range(1 << m)]
    pairs = defaultdict(int)
    for x, y in combinations(range(1 << m), 2):
        pairs[x ^ y] += F[x] * F[y]
    grades = defaultdict(int)
    count = 0
    for D in range(1, 1 << m):
        cs = components(D, scopes)
        roots = sum(c & -c for c in cs)
        Z = sum(F[x] * F[x ^ D] for x in range(1 << m) if not x & roots)
        assert pairs[D] == (1 << (len(cs)-1)) * Z
        grades[len(cs)] += Z
        count += 1
    target = 2 * sum(pairs.values())
    assert target == sum((1 << c) * z for c, z in grades.items())
    for b in precisions:
        assert (target - sum((1 << c) * z for c, z in grades.items() if c < b)) % (1 << b) == 0
    if all(v in (0, 1) for v in F):
        P = sum(F)
        assert target == P * (P-1)
        assert (P - target) % 4 == P % 2
    return count


def comb(h):
    # Backbone variables 0..h-1, pendant variables h..2h-1.
    return [((i,i+1), (1,0,0,1)) for i in range(h-1)] + [((i,h+i), (1,1,0,1)) for i in range(h)]


def test():
    count = 0
    for a,b in product(range(16), repeat=2):
        count += verify(3,[((0,1),tuple(a>>i&1 for i in range(4))),((1,2),tuple(b>>i&1 for i in range(4)))],range(1,6))
    rng = Random(20261231)
    for _ in range(150):
        m=5
        scopes=[(0,1),(1,2,3),(3,4),(0,4)]
        factors=[(S,tuple(rng.randrange(-2,3) for _ in range(1<<len(S)))) for S in scopes]
        count += verify(m,factors,range(1,7))
    odd_masks=0
    for h in range(1,10):
        factors=comb(h)
        scopes=[S for S,_ in factors]
        backbone=(1<<h)-1
        # All witnesses, enumerated explicitly from the proven characterization.
        valid=[x for x in range(1<<(2*h)) if value(x,factors)]
        assert valid == [0]+[backbone|(u<<h) for u in range(1<<h)]
        by_mask=defaultdict(int)
        for x,y in combinations(valid,2):
            by_mask[x^y]+=1
        for u in range(1<<h):
            D=backbone|(u<<h)
            assert len(components(D,scopes))==1 and by_mask[D]==1
            odd_masks+=1
        print(f'peigne h={h}: {1<<h} masques connexes de contribution impaire')
    cube_masks=0
    for k in range(1,4):
        n=1<<k
        factors=[((a,a^(1<<j)),(1,0,0,1)) for a in range(n) for j in range(k) if not a>>j&1]
        factors += [((a,n+a),(1,1,0,1)) for a in range(n)]
        scopes=[S for S,_ in factors]
        backbone=(1<<n)-1
        valid=[x for x in range(1<<(2*n)) if value(x,factors)]
        assert valid == [0]+[backbone|(u<<n) for u in range(1<<n)]
        by_mask=defaultdict(int)
        for x,y in combinations(valid,2):
            by_mask[x^y]+=1
        orbits=set()
        for u in range(1<<n):
            D=backbone|(u<<n)
            assert len(components(D,scopes))==1 and by_mask[D]==1
            orbit=[sum(((u>>a)&1)<<(a^t) for a in range(n)) for t in range(n)]
            orbits.add(min(orbit))
            cube_masks+=1
        assert len(orbits)*n >= 1<<n
        print(f'cube k={k}: {1<<n} masques, {len(orbits)} orbites de translation')
    print(f'{cube_masks} masques impairs supplémentaires sur cubes')
    print(f'406 réseaux; {count} identités par masque; {256*5+150*6} congruences; {odd_masks} masques de peigne impairs')

if __name__ == '__main__':
    test()
