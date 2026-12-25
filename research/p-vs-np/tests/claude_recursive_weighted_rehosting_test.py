# SPDX-License-Identifier: Apache-2.0
"""Finite exact tests of recursive capacitated signed rehosting, not a proof."""
from fractions import Fraction
from itertools import product
from math import comb, prod
from random import Random


def params(i):
    t = i if i >= 64 else 2
    b, d = t * (i + 4), i + 4
    B = b * d
    return t, b, d, B, (16 * t + 1) * B


def stages(i):
    while True:
        t, b, d, B, A = params(i)
        yield i, t, B, A
        if i < 64:
            return
        j = (A - 1).bit_length()
        assert 2 * j <= i
        i = j


def numeric_tests():
    bounds = chains = 0
    for i in [0, 1, 2, 5, 16, 63, 64, 128]:
        t, b, _, _, _ = params(i)
        for n in [2, 3, 7, 11]:
            L, R = (1 << i) * n, 16 * t * b * n
            for s in range(1, n + 1):
                q = b * s // t
                assert comb(L, s) * comb(b * s, q) * (b * s)**q * 8**s < R**q
                bounds += 1
    for i in list(range(10001)) + [10**6, 10**12, 10**100]:
        chain = list(stages(i))
        cap = prod(Fraction(t, t - 1) for _, t, _, _ in chain)
        assert cap < 4 and chain[-1][3] <= 296274
        # Avoid constructing the huge 2**i: compare the extra exponent only.
        extra = sum(j for j, _, _, _ in chain) - i
        Bprod = prod(B for _, _, B, _ in chain)
        assert (1 << extra) <= (1 << 16) * (i + 2)**8
        assert Bprod <= (1 << 32) * (i + 2)**11
        assert (1 << extra) * Bprod <= (1 << 48) * (i + 2)**19
        chains += 1
    return bounds, chains


def peel(g, w, cap):
    for mask in range(1, 1 << len(g)):
        loads = {}
        for u, row in enumerate(g):
            if mask >> u & 1:
                for v in row:
                    loads[v] = loads.get(v, 0) + w[u]
        if min(loads.values()) > cap:
            return False
    return True


def selections(g, w, cap, nr):
    for p in product(*(range(1, 1 << len(row)) for row in g)):
        reserved, actual = [0] * nr, [0] * nr
        chosen = []
        for u, mask in enumerate(p):
            for k, v in enumerate(g[u]):
                if mask >> k & 1:
                    reserved[v] += w[u]
            k = (mask & -mask).bit_length() - 1
            chosen.append(k)
            actual[g[u][k]] += w[u]
        if max(reserved) <= cap:
            sign = (-1)**sum(mask.bit_count() + 1 for mask in p)
            yield sign, tuple(chosen), tuple(actual)


def path_graph(g, h):
    return [tuple(z for v in row for z in h[v]) for row in g]


def contraction(wires, tables, hosts, nr):
    total = 0
    for bits in product((0, 1), repeat=len(wires)):
        local = [[] for _ in tables]
        for (u, v), bit in zip(wires, bits):
            local[u].append(bit)
            local[v].append(bit)
        vals = [1] * nr
        for u, tab in enumerate(tables):
            vals[hosts[u]] *= tab[tuple(local[u])]
        total += prod(vals)
    return total


def layered_tests():
    rng = Random(20261225)
    accepted = branches = contractions = nonzero = 0
    for _ in range(1500):
        g = [tuple(rng.randrange(3) for _ in range(rng.randint(1, 2))) for _ in range(3)]
        h = [tuple(rng.randrange(2) for _ in range(rng.randint(1, 2))) for _ in range(3)]
        wires = [(rng.randrange(3), rng.randrange(3)) for _ in range(rng.randrange(4))]
        w = tuple(sum((u == j) + (v == j) for u, v in wires) for j in range(3))
        c1, c2 = rng.randint(2, 5), rng.randint(3, 7)
        if not peel(g, w, c1):
            continue
        first = list(selections(g, w, c1, 3))
        assert sum(a for a, _, _ in first) == 1
        if not all(peel(h, mid, c2) for _, _, mid in first):
            continue
        tables = [{b: rng.choice((-1, 0, 1)) for b in product((0, 1), repeat=k)} for k in w]
        orig = contraction(wires, tables, (0, 1, 2), 3)
        total = zsum = 0
        for a, p, mid in first:
            second = list(selections(h, mid, c2, 2))
            assert sum(b for b, _, _ in second) == 1
            for b, q, final in second:
                chosen_mid = tuple(g[u][p[u]] for u in range(3))
                host = tuple(h[v][q[v]] for v in chosen_mid)
                flat = path_graph(g, h)
                index = [sum(len(h[v]) for v in g[u][:p[u]]) + q[chosen_mid[u]] for u in range(3)]
                assert tuple(flat[u][index[u]] for u in range(3)) == host
                direct_load = tuple(sum(w[u] for u in range(3) if host[u] == v) for v in range(2))
                assert direct_load == final and max(final) <= c2
                # Contraction after identifying hosts; inactive path copies have zero-bit wires.
                value = contraction(wires, tables, host, 2)
                assert value == orig
                total += a * b * value
                zsum += a * b
                branches += 1
                contractions += 1
        assert zsum == 1 and total == orig
        accepted += 1
        nonzero += orig != 0
    # Reconvergent paths: layered signed sum is 1, naive path-subset sum is 2.
    g, h, w = [(0, 1)], [(0,), (0,)], (1,)
    assert peel(g, w, 1)
    first = list(selections(g, w, 1, 2))
    assert all(peel(h, mid, 1) for _, _, mid in first)
    assert sum(a * b for a, _, mid in first for b, _, _ in selections(h, mid, 1, 1)) == 1
    assert sum(a for a, _, _ in selections(path_graph(g, h), w, 1, 1)) == 2
    return accepted, branches, contractions, nonzero


if __name__ == '__main__':
    print('collision bounds, recurrence chains:', numeric_tests())
    print('layered cases, branches, contractions, nonzero originals:', layered_tests())
    print('reconvergent-path counterexample: exact 1 != 2')
