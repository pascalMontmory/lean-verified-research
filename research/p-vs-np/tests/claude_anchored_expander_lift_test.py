# SPDX-License-Identifier: Apache-2.0
"""Exact finite tests for an anchored expander-walk lift (not a Lean proof)."""
from itertools import product
from random import Random
from fractions import Fraction

RNG = Random(20261225)

def neighbors(x, k):
    m = 1 << (k//2)
    a,b = x % m, x//m
    return tuple(((a+s*(2*b+c))%m)+m*b for c in (0,1) for s in (-1,1)) + tuple(a+m*((b+s*(2*a+c))%m) for c in (0,1) for s in (-1,1))

def kernel(k):
    # 9 MGG steps on the even part, refresh the last bit for odd k.
    q, q0 = 1<<k, 1<<(2*(k//2))
    adj = [neighbors(x,k) for x in range(q0)]
    assert all(adj[x].count(y)==adj[y].count(x) for x in range(q0) for y in range(q0))
    K=[]
    for x in range(q0):
        v=[0]*q0; v[x]=1
        for _ in range(9):
            w=[0]*q0
            for u, count in enumerate(v):
                for y in adj[u]: w[y]+=count
            v=w
        K.append(v)
    B=1<<(27+(k%2))
    out=[[K[x%q0][y%q0] for y in range(q)] for x in range(q)]
    assert all(sum(row)==B for row in out)
    assert all(out[x][y]==out[y][x] for x in range(q) for y in range(q))
    return out,B

def count(K, lists, i):
    q=len(K)
    # gamma_1 and last two coordinates are 0.  i+1 states in between.
    total=0
    for a in lists[0] & lists[-1] & lists[-2]:
        v=[int((a^x) in lists[1]) for x in range(q)]
        for j in range(2,i+2):
            v=[sum(v[x]*K[x][y] for x in range(q)) if (a^y) in lists[j] else 0 for y in range(q)]
        total+=sum(v)
    return total

def test_rectangles():
    cases=nonzero=0
    for k in (3,4,5,6):
        q=1<<k; K,B=kernel(k)
        for i in (0,1,2,4,8):
            S=q*B**i
            for _ in range(65):
                r=RNG.randrange(1,q//4)
                # Force a common anchor in half the samples to avoid vacuity.
                a=RNG.randrange(q)
                lists=[]
                for j in range(i+4):
                    if j in (0,i+2,i+3) and _%2==0:
                        lists.append({a}|set(RNG.sample([x for x in range(q) if x!=a],r-1)))
                    else: lists.append(set(RNG.sample(range(q),RNG.randrange(1,r+1))))
                r0=max(map(len,lists))
                X=count(K,lists,i)
                assert 4*(1<<i)*X < S*r0
                cases+=1; nonzero+=bool(X)
    return cases,nonzero

def test_rounding():
    # A toy exact sampler with iid states, B=Q; explicit seeds, not MGG.
    q=8; i=2; F=1<<i
    seeds=list(product(range(q),repeat=i+1)); S=len(seeds)
    checks=nonzero=0
    for n in (128,129,160,257):
        L=F*n
        for _ in range(60):
            a=RNG.randrange(q); lists=[{a}]+[{RNG.randrange(q)} for _ in range(i+1)]+[{a},{a}]
            def hit(seed): return sum(all((a^x) in R for x,R in zip((0,)+seed+(0,0),lists)) for a in range(q))
            X=sum(map(hit,seeds)); actual=sum(hit(seeds[u%S]) for u in range(L))
            assert actual <= ((L+S-1)//S)*X
            assert actual < n
            checks+=1; nonzero+=bool(actual)
    return checks,nonzero

def test_cayley():
    # increments in a 2-dimensional subspace; arbitrary sequences of choices.
    H=set(range(4)); checks=0
    for steps in product(H,repeat=4):
        gammas=[0]
        for e in steps: gammas.append(gammas[-1]^e)
        assert [a for a in range(64) if all((a^g) in H for g in gammas)]==list(range(4))
        checks+=1
    # toy congestion: all rows have r admissible sites, 16 A n + 1 rows active
    A=1; Q=64; r=4; n=128; F=32
    active=(16*A*n+1)*r; capacity=16*A*n*r
    assert F*n>=16*A*n+1 and active<=2*n*Q and active>capacity
    return checks,(active,capacity)

if __name__=='__main__':
    assert 9*25**9 < 32**9  # rho=(25/32)^(9/2) < 1/3
    print('rectangles, nonzero:',test_rectangles())
    print('rounding, nonzero:',test_rounding())
    print('Cayley paths, (active, capacity):',test_cayley())
