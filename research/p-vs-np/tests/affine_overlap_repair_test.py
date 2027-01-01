# SPDX-License-Identifier: Apache-2.0
"""Finite exact tests of active-intersection repair of affine XOR sums.
Not a test of the external asymptotic lower bound.
"""
from itertools import combinations
from functools import reduce
from operator import xor
from fractions import Fraction
from random import Random
from time import perf_counter


def translate(S, x):
    return frozenset(y ^ x for y in S)


def span(basis):
    S = {0}
    for b in basis:
        S |= {x ^ b for x in S}
    return frozenset(S)


def dim(S):
    assert len(S) and len(S) & (len(S)-1) == 0
    return len(S).bit_length()-1


def dot(a, b):
    return (a & b).bit_count() & 1


def affine_sets(n):
    spaces = {frozenset({0})}
    for v in range(1, 1 << n):
        spaces |= {S | translate(S, v) for S in list(spaces)}
    return sorted({translate(S, x) for S in spaces for x in range(1 << n)},
                  key=lambda S: (len(S), tuple(sorted(S))))


def mask(S):
    return sum(1 << v for v in S)


def check(n, E, branches, counters, repair=True):
    X = frozenset(range(1 << n))
    assert reduce(xor, map(mask, branches), 0) == mask(E)
    q = [Fraction(len(S & E), len(E)) for S in branches]
    M = sum(q)
    assert M >= 1
    taus = [dim(E)-dim(S & E) if S & E else 0 for S in branches]
    for a, t in zip(q, taus):
        if a:
            assert a == Fraction(1, 1 << t)
    assert sum(a*t for a,t in zip(q,taus)) == M*sum((a/M)*t for a,t in zip(q,taus))
    counters['identities'] += 1
    active_sum = 0
    repair_sum = 0
    residual_sum = 0
    for x in E:
        A = [j for j,S in enumerate(branches) if x in S]
        inactive = [j for j,S in enumerate(branches) if x not in S]
        assert len(A) % 2 == 1
        U = frozenset.intersection(*(translate(branches[j], x) for j in A))
        I = U & E
        r, tau = dim(U)-dim(I), dim(E)-dim(I)
        assert r <= len(inactive)
        assert tau <= sum(taus[j] for j in A)
        # One linear separating form per inactive affine support.
        residual = set()
        for j in inactive:
            S = translate(branches[j], x) & U
            if S:
                residual.symmetric_difference_update([S])
        assert r <= len(residual) <= len(inactive)
        residual_sum += len(residual)
        forms = []
        for S in residual:
            w = next(a for a in range(1, 1 << n) if all(dot(a,z)==1 for z in S))
            forms.append(w)
        V = frozenset(z for z in U if all(dot(w,z)==0 for w in forms))
        assert V <= I
        counters['patterns'] += 1
        counters['residual_improvements'] += int(len(residual) < len(inactive))
        active_sum += len(A)
        repair_sum += r+tau
        if repair:
            # Construct a basis of forms on U that are zero on E, with common kernel I.
            J = U
            checks = []
            for w in range(1, 1 << n):
                if all(dot(w,z)==0 for z in E) and any(dot(w,z) for z in J):
                    J = frozenset(z for z in J if dot(w,z)==0)
                    checks.append(w)
            assert J == I and len(checks) == r
            # Independent complement of I in E; each output has exactly one witness.
            C = frozenset({0})
            covered = I
            for u in E:
                if u not in covered:
                    C |= translate(C,u)
                    covered |= translate(covered,u)
            assert covered == E and dim(C) == tau
            outputs = [z ^ u for z in U if all(dot(w,z)==0 for w in checks) for u in C]
            assert len(outputs)==len(set(outputs))==len(E) and set(outputs)==E
            counters['outputs'] += len(outputs)
    assert Fraction(active_sum,len(E)) == M
    assert Fraction(repair_sum,len(E)) <= Fraction(residual_sum,len(E))+sum(a*t for a,t in zip(q,taus))
    assert Fraction(residual_sum,len(E)) <= len(branches)-M
    counters['average_bounds'] += 1


def main():
    start = perf_counter()
    counters = dict(identities=0, patterns=0, outputs=0, average_bounds=0, residual_improvements=0)
    for n in (1,2,3):
        flats=affine_sets(n)
        targets={mask(S):S for S in flats if 0 in S}
        # Exhaustive DISTINCT nonempty affine terms, up to 4.
        for k in range(1,5):
            for branches in combinations(flats,k):
                E=targets.get(reduce(xor,map(mask,branches),0))
                if E is not None:
                    check(n,E,branches,counters)
    exhaustive = dict(counters)
    rng=Random(139)
    for n in (4,5,6):
        X=frozenset(range(1<<n))
        for _ in range(120):
            E=span([rng.randrange(1<<n) for _ in range(rng.randrange(n+1))])
            branches=[E]
            # Add exact zero triples A xor A0 xor A1 = 0, plus paired copies.
            for _ in range(rng.randrange(1,6)):
                W=span([rng.randrange(1<<n) for _ in range(rng.randrange(1,n+1))])
                S=translate(W,rng.randrange(1<<n))
                if len(S)>1:
                    w=next(w for w in range(1,1<<n) if len({dot(w,x) for x in S})==2)
                    branches.extend([S,*[frozenset(x for x in S if dot(w,x)==a) for a in (0,1)]])
                else:
                    branches.extend([S,S])
            check(n,E,branches,counters)
    # Sharp inactive-count example, unique active branch on E.
    for d in range(1,9):
        n=d+1; E=frozenset({0,1<<d}); X=frozenset(range(1<<n))
        branches=[X]+[frozenset(x for x in X if (x & ((1<<(j+1))-1))==(1<<j)) for j in range(d)]
        check(n,E,branches,counters)
        assert all(sum(x in S for S in branches)==1 for x in E)
        assert dim(X)-dim(E)==len(branches)-1
    # Distinct zero triples cancel only AFTER restriction to the active space.
    E=frozenset({0,1}); W=frozenset({0,1,2,3})
    branches=[W,frozenset({2,3}),frozenset({2,6}),frozenset({2}),frozenset({6})]
    check(3,E,branches,counters)
    assert len(set(branches))==5 and all(sum(x in S for S in branches)==1 for x in E)
    residual=set()
    for S in branches[1:]:
        if S & W: residual.symmetric_difference_update([S & W])
    assert residual=={frozenset({2,3})}
    # Distinct active hyperplanes; at 0 every branch is active and needed
    # for the intersection method (any proper subset allows an odd unit vector).
    for n in (3,5,7,9):
        X=frozenset(range(1<<n)); E=frozenset(x for x in X if x.bit_count()%2==0)
        branches=[frozenset(x for x in X if not x&(1<<j)) for j in range(n)]
        check(n,E,branches,counters,repair=n<=7)
        for j in range(n):
            assert 1<<j not in E and all(1<<j in S for i,S in enumerate(branches) if i!=j)
    print('exhaustive:', exhaustive)
    print('total:', counters)
    print('elapsed_seconds:', round(perf_counter()-start,3))

if __name__=='__main__':
    main()
