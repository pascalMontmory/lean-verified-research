# SPDX-License-Identifier: Apache-2.0
"""Finite exact tests for the anchored-output multicover lemma."""
from collections import Counter
from fractions import Fraction
from math import comb
from random import Random

rng = Random(20261225)

def check_expectation():
    checks = 0
    for k in (64, 96, 128, 192, 256, 384, 512):
        for ell in (3, 4, 5, 8, 12, 16, 24, 32):
            if 4*ell > k:
                continue
            i = k
            d = i + 4
            p = Fraction(4*ell, k)
            deficit = sum((ell-h)*comb(k,h)*p**h*(1-p)**(k-h)
                          for h in range(ell))
            # Exact counterpart of the proof's Chernoff estimate.
            assert deficit < Fraction(1,8)
            m = i*k//(16*ell)
            assert m*p + d*deficit < Fraction(i,2)
            checks += 1
    return checks

def multicover(words, ell, initial):
    chosen = set(initial)
    for w in words:
        missing = ell - len(chosen.intersection(w))
        if missing > 0:
            chosen.update(sorted(set(w)-chosen)[:missing])
    assert all(len(chosen.intersection(w)) >= ell for w in words)
    return chosen

def check_abstract_layout():
    checks = 0
    # k distinct classes per word, shared among many words. The universe
    # size is small enough to exercise the quantitative multicover lemma.
    for k in (64, 96, 128, 192, 256):
        i=k; d=i+4; ell=3; m=i*k//(16*ell)
        for _ in range(30):
            words = [set(rng.sample(range(m), k)) for j in range(d)]
            # Random first phase, then deterministic repairs.
            for trial in range(100):
                initial = {x for x in range(m) if rng.randrange(k)<4*ell}
                chosen = multicover(words,ell,initial)
                if len(chosen)<i:
                    break
            else:
                raise AssertionError('no inexpensive cover in 100 trials')
            assert len(chosen)<i
            checks += 1
    return checks

def check_actual_rectangles():
    checks = pairs = 0
    for k in (4,5,6):
        i=k; Q=1<<k; n=2*Q; L=(1<<i)*n; d=i+4
        types=16; mask=(1<<types)-1
        assert L%types==0
        for _ in range(40):
            # Arbitrary truth tables in u, normalized up to complement.
            tables = [[rng.randrange(1<<types) for _ in range(2)] for q in range(k)]
            gamma = [[rng.choice(tables[q]) ^ (mask if rng.randrange(2) else 0)
                      for q in range(k)] for j in range(d)]
            words = [{(q,min(g,mask^g)) for q,g in enumerate(row)} for row in gamma]
            universe = sorted(set.union(*words))
            chosen = sorted(multicover(words,3,{v for v in universe if rng.randrange(3)==0}))
            assert all(len(w)==k for w in words)
            def value(v,u,a):
                q,g=v
                return ((a>>q)^(g>>u))&1
            def signature(u,a):
                return tuple(value(v,u,a) for v in chosen)
            fiber=Counter(signature(u,a) for u in range(types) for a in range(Q))
            sig,count=fiber.most_common(1)[0]
            assert count*(1<<len(chosen)) >= types*Q
            fixed=dict(zip(chosen,sig))
            lists=[]
            for row, w in zip(gamma,words):
                pick=sorted(w.intersection(chosen))[:3]
                constraints={q:fixed[q,g] ^ int(row[q]!=g) for q,g in pick}
                R={a for a in range(Q) if all((a>>q)&1==v for q,v in constraints.items())}
                assert len(R)==Q//8
                lists.append(R)
            X=0
            for u in range(types):
                shifts=[sum(((g>>u)&1)<<q for q,g in enumerate(row)) for row in gamma]
                for a in range(Q):
                    hit=all(a^g in R for g,R in zip(shifts,lists))
                    if signature(u,a)==sig:
                        assert hit
                    X+=hit
                    pairs+=1
            assert X>=count
            X*=L//types
            assert X*(1<<len(chosen))>=L*Q
            checks+=1
    return checks,pairs

def check_distinct_counterexample():
    # All k*d output classes distinct, but rectangular count X=2L.
    checks=0
    for k in (4,5,6):
        i=k; d=i+4; Q=1<<k; n=2*Q; L=(1<<i)*n
        h=d.bit_length(); U=1<<h
        fs=[tuple((u&j).bit_count()%2 for u in range(U)) for j in range(1,d+1)]
        signatures={tuple(((a>>q)&1)^f[u] for u in range(U) for a in range(Q))
                    for q in range(k) for f in fs}
        assert len(signatures)==k*d
        assert all(tuple(1-v for v in z) not in signatures for z in signatures)
        count=sum(all((a^(Q-1 if f[u] else 0)) in (0,Q-1) for f in fs)
                  for u in range(U) for a in range(Q))
        assert count==2*U
        X=count*(L//U)
        assert X==2*L and X//(2*n)==1<<i
        # A0=1 miniature: real capacity violation if i>=5.
        if i>=5:
            assert X>16*n*2 and 16*n*2+1<=2*n*Q
        checks+=1
    return checks

if __name__=='__main__':
    print('Exact rational parameter checks:',check_expectation())
    print('Abstract multicover instances:',check_abstract_layout())
    print('Actual rectangle instances, type-site pairs:',check_actual_rectangles())
    print('Maximal-distinctness counterexamples:',check_distinct_counterexample())
    print('All assertions passed.')
