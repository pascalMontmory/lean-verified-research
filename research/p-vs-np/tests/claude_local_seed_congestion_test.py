# SPDX-License-Identifier: Apache-2.0
"""Exact finite checks for the local-seed congestion lemma; no Lean claim."""
from collections import Counter
from random import Random

rng = Random(20261225)

def word(u, bits):
    return sum(((u >> b) & 1) << h for h, b in enumerate(bits))

def rect_count(rows, masks, values, k):
    total = 0
    for row in rows:
        known = target = 0
        for x, mask, value in zip(row, masks, values):
            v = (x ^ value) & mask
            if (v ^ target) & known & mask:
                break
            target |= v
            known |= mask
        else:
            total += 1 << (k - known.bit_count())
    return total

def bit_local():
    checks = pairs = 0
    for trial in range(48):
        k = 4 + trial % 3
        s, d, c, ell = 2*k+1, k+4, 2, 2
        L = 1 << s
        msg = [rng.randrange(1 << c) for _ in range(L)]
        v, count = Counter(msg).most_common(1)[0]
        fiber = [u for u in range(L) if msg[u] == v]
        deps, tables = [], []
        for j in range(d):
            perm = rng.sample(range(s), 2*k)
            deps.append([perm[2*q:2*q+2] for q in range(k)])
            tables.append([[rng.randrange(16) for q in range(k)] for h in range(1 << c)])
        # Random masks until every coordinate has ell fully fixed dependencies.
        while True:
            B = set(rng.sample(range(s), s-2))
            A = set(rng.sample(range(k), k-1))
            hits = [[q for q in A if set(deps[j][q]) <= B] for j in range(d)]
            if min(map(len, hits)) >= ell:
                break
        Bmask = sum(1 << b for b in B)
        Amask = sum(1 << q for q in A)
        pattern, freq = Counter(u & Bmask for u in fiber).most_common(1)[0]
        active = [u for u in fiber if u & Bmask == pattern]
        assert len(active) == freq and freq * (1 << len(B)) >= count
        assert count * (1 << c) >= L
        def out(u, j):
            return sum(((tables[j][msg[u]][q] >> word(u, deps[j][q])) & 1) << q for q in range(k))
        masks = [sum(1 << q for q in h[:ell]) for h in hits]
        values = [out(active[0], j) & masks[j] for j in range(d)]
        rows = [tuple(out(u, j) for j in range(d)) for u in range(L)]
        for u in active:
            for a in range(1 << k):
                if a & Amask == 0:
                    assert all(((a ^ x) & m) == y for x,m,y in zip(rows[u],masks,values))
                    pairs += 1
        X = rect_count(rows, masks, values, k)
        assert X >= freq * (1 << (k-len(A)))
        assert X * (1 << (c+len(A)+len(B))) >= L * (1 << k)
        checks += 1
    return checks, pairs

def word_local():
    checks = 0
    for trial in range(48):
        k = 4 + trial % 3
        s, d, c, b = 2*k+1, k+4, 2, k-3
        L = 1 << s
        msg = [rng.randrange(1 << c) for _ in range(L)]
        v, count = Counter(msg).most_common(1)[0]
        fiber = [u for u in range(L) if msg[u] == v]
        deps = [rng.sample(range(s), b) for j in range(d)]
        tables = [[[rng.randrange(1 << k) for _ in range(1 << b)] for j in range(d)] for h in range(1 << c)]
        rows = [tuple(tables[msg[u]][j][word(u,deps[j])] for j in range(d)) for u in range(L)]
        lists = [set(rows[u][j] for u in fiber) for j in range(d)]
        assert max(map(len,lists)) <= 1 << b
        X0 = sum(all(x in R for x,R in zip(row,lists)) for row in rows)
        assert X0 >= count and X0 * (1 << c) >= L
        checks += 1
    return checks

def cyclic(k, h, m, host_factor):
    i, s, d = k, 2*k+1, k+4
    ell = (16*host_factor-1).bit_length()
    A = set(range(0,k-3,h))
    B = {b for b in range(s) if (b//h) % m == 0}
    hits = [sum((q+j)%s in B for q in A) for j in range(d)]
    assert min(hits) >= ell >= 3
    cost = len(A)+len(B)
    Q, n, r = 1 << k, 1 << (k+1), 1 << (k-ell)
    X = 1 << (s+k-cost)
    capacity = 16*host_factor*n*r
    assert X > capacity and capacity+1 <= 2*n*Q
    return k, ell, min(hits), len(A), len(B), i+ell-cost, (16*host_factor-1).bit_length()

def sufficient_constants():
    # p=1/16, t=1, Delta=1; check the analytical sufficient conditions exactly.
    k = i = 1 << 16
    s, d = 2*k+1, k+4
    host = (16*i+1)*i*(i+4)**2
    ell = (16*host-1).bit_length()
    assert ell < k
    threshold = max(2*ell, 8*(4*d-1).bit_length())
    assert k >= 16**2*threshold
    cost = (s+k)//4
    assert i+ell-cost > (16*host-1).bit_length()
    return k, ell, threshold, cost, i+ell-cost

if __name__ == '__main__':
    print('bit-local cases, restricted pairs:', bit_local())
    print('word-local cases:', word_local())
    print('cyclic miniature:', cyclic(64,4,4,1))
    i = 4096
    print('cyclic actual host factor:', cyclic(i,8,8,(16*i+1)*i*(i+4)**2))
    print('sufficient constants:', sufficient_constants())
