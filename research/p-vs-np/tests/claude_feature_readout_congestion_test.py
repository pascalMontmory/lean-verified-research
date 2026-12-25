# SPDX-License-Identifier: Apache-2.0
"""Finite checks for the arbitrary-feature and unbounded-fanout variants."""
from collections import Counter, defaultdict
from random import Random

rng = Random(20261225)

def bits(x, S):
    return sum(((x >> b) & 1) << j for j,b in enumerate(S))

def run(kind):
    cases = pairs = 0
    for trial in range(24):
        k = 5 + trial % 2
        s, d, m, ell = 2*k+1, k+4, 2*k+3, 2
        L = 1 << s
        msg = [rng.randrange(4) for _ in range(L)]
        features = [rng.randrange(1 << m) for _ in range(L)]
        v, count = Counter(msg).most_common(1)[0]
        fiber = [u for u in range(L) if msg[u] == v]
        deps, tables = [], []
        for j in range(d):
            if kind == 'unary':
                choices = rng.sample(range(m), 3)
                D = [() if rng.randrange(5)==0 else (rng.choice(choices),) for q in range(k)]
            else:
                h = 1 + trial%2
                perm = rng.sample(range(m), h+k)
                D = [tuple(perm[:h]+[perm[h+q]]) for q in range(k)]
            deps.append(D)
            tables.append([[rng.randrange(1 << (1 << len(S))) for S in D] for t in range(4)])
        while True:
            A = set(rng.sample(range(k), k-1))
            B = set(rng.sample(range(m), m-2))
            selected, free = [], []
            for D in deps:
                if kind == 'unary':
                    groups = defaultdict(list)
                    for q,S in enumerate(D):
                        groups[S].append(q)
                    J, good = [], 0
                    for S, group in groups.items():
                        if not S:
                            J.extend(q for q in group if q in A)
                            good += sum(q in A for q in group)
                            continue
                        for q,r in zip(group[::2],group[1::2]):
                            if q in A and r in A:
                                J.extend([q,r]); good += 1
                        if len(group)%2 and group[-1] in A and S[0] in B:
                            J.append(group[-1]); good += 1
                    H = set(b for q in J for b in D[q])-B
                    assert len(J)-len(H) >= good
                else:
                    counts = Counter(b for S in D for b in S)
                    heavy = {b for b,f in counts.items() if f>2}
                    J = [q for q in A if set(D[q])-heavy <= B]
                    H = set(b for q in J for b in D[q])-B
                    assert H <= heavy
                selected.append(J); free.append(sorted(H))
            if min(len(J)-len(H) for J,H in zip(selected,free)) >= ell:
                break
        Bmask = sum(1 << b for b in B)
        Amask = sum(1 << q for q in A)
        pattern, freq = Counter(features[u]&Bmask for u in fiber).most_common(1)[0]
        active = [u for u in fiber if features[u]&Bmask == pattern]
        assert len(active)==freq and freq*(1<<len(B)) >= count
        def out(f,j,t):
            return sum(((tables[j][t][q] >> bits(f,S)) & 1) << q for q,S in enumerate(deps[j]))
        masks, patterns = [], []
        for j,(J,H) in enumerate(zip(selected,free)):
            mask = sum(1<<q for q in J)
            allowed = set()
            for w in range(1<<len(H)):
                f = pattern | sum(((w>>q)&1)<<b for q,b in enumerate(H))
                allowed.add(out(f,j,v)&mask)
            assert len(allowed)*(1<<(k-len(J))) <= 1<<(k-ell)
            masks.append(mask); patterns.append(allowed)
        rows = [tuple(out(f,j,t) for j in range(d)) for f,t in zip(features,msg)]
        def inside(row,a):
            return all(((x^a)&mask) in allowed for x,mask,allowed in zip(row,masks,patterns))
        X = sum(inside(row,a) for row in rows for a in range(1<<k))
        for u in active:
            for a in range(1<<k):
                if a&Amask==0:
                    assert inside(rows[u],a)
                    pairs += 1
        assert X >= freq*(1<<(k-len(A)))
        assert X*(1<<(2+len(A)+len(B))) >= L*(1<<k)
        cases += 1
    return cases,pairs

def params():
    out = []
    for t,k,den,multiple,Delta in [(1,1<<30,256,62,None),(2,1<<60,128,30,1<<25)]:
        i,d,m = k,k+4,multiple*k
        host = (16*i+1)*i*(i+4)**2
        ell = (16*host-1).bit_length()
        if Delta is None:
            assert (k//2) >= den**2 * max(2*ell,8*(4*d-1).bit_length())
        else:
            C = 1+t*(Delta-1)
            zden = den**(t+1)
            assert k >= 16*C*(4*d*C-1).bit_length()*zden
            assert k >= 4*(ell+t*k//(Delta+1))*zden
        assert 4*(k+m) <= (i-1)*den
        out.append((t,k,ell,multiple,den))
    return out

if __name__ == '__main__':
    print('unary arbitrary features:',run('unary'))
    print('heavy-light arbitrary features:',run('heavy'))
    print('exact asymptotic examples:',params())
