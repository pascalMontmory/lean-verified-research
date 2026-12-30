#!/usr/bin/env python3
"""Finite exact tests for the envelope evaluation / sampling obstruction.
Original code, Apache-2.0. No external dependencies.
"""
from fractions import Fraction

count = dict(rounding=0, signed_unique=0, decomposition=0, ambiguity=0)
# All Boolean truth tables on up to three bits. Denominator 2D for W.
for m in range(4):
    D = 1 << m
    for mask in range(1 << D):
        c = mask.bit_count()
        p = (2 * (D - c), 2 * c)
        # W has slack at most one unit on grid 1/(2D).
        for extra0, extra1 in ((0, 0), (1, 0), (0, 1)):
            W = (p[0] + extra0, p[1] + extra1)
            assert sum(W) <= 2 * D + 1 and all(w >= x for w, x in zip(W, p))
            assert W[1] // 2 == c
            # A direct sampler uses just m unbiased bits, independently of W evaluation.
            assert sum((mask >> y) & 1 for y in range(D)) == c
            count['rounding'] += 1
    # At exactly 1/D slack, identical W can dominate consecutive counts.
    for c in range(D):
        w = (D-c, c+1)
        assert sum(w) == D+1
        assert all(w[i] >= p[i] for p in ((D-c,c),(D-c-1,c+1)) for i in range(2))
        count['ambiguity'] += 1

# Promised unique or zero witness, with explicit constant term and signed terms.
for m in range(8):
    D = 1 << m
    for witness in range(-1, D):
        for b in (0, 1):
            v = 0
            for flag in (0, 1):
                for y in range(D):
                    # flag=0: constant unit only for b=0,y=0.
                    # flag=1: +1 for b=1, -1 for b=0 on satisfying y.
                    term = int(b == 0 and y == 0) if flag == 0 else (2*b-1)*int(y == witness)
                    v += term
            assert v == int(b == int(witness >= 0))
            count['signed_unique'] += 1

# Every exact positive-minus-negative count decomposition with denominator D,
# negative mass beta<=1/2, and deterministic target. Verify positive sampler bound.
for D in (1, 2, 4, 8, 16, 32, 64):
    for neg_total in range(D//2+1):
        for neg0 in range(neg_total+1):
            neg = (neg0, neg_total-neg0)
            for b in (0, 1):
                pos = tuple(neg[i] + D*int(i == b) for i in (0, 1))
                alpha = Fraction(sum(pos), D)
                beta = Fraction(sum(neg), D)
                assert alpha-beta == 1 and alpha+beta <= 2
                prob = Fraction(pos[b], sum(pos))
                assert prob >= 1/alpha >= Fraction(2, 3)
                count['decomposition'] += 1
print(count)
print('TOTAL', sum(count.values()))
