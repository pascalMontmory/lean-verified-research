# SPDX-License-Identifier: Apache-2.0
# Exact finite checks of affine branch repair. No external dependencies.
from itertools import product, combinations_with_replacement
from collections import Counter
from fractions import Fraction
from random import Random
from time import perf_counter

def span(xs):
    s={0}
    for x in xs: s |= {y^x for y in s}
    return s

def basis(xs):
    b=[]; s={0}
    for x in sorted(xs):
        if x not in s: b.append(x); s |= {y^x for y in s}
    return b

def dot(x,y): return (x&y).bit_count()%2

def dimension(s):
    d=len(s).bit_length()-1
    assert len(s)==2**d
    return d

def repair(W,E,d):
    I=W&E; r=dimension(W)-dimension(I); t=dimension(E)-dimension(I)
    # Choose independent restrictions to W of linear forms vanishing on E.
    wb=basis(W); seen={0}; forms=[]
    for f in range(1,1<<d):
        if any(dot(f,x) for x in E): continue
        v=sum(dot(f,w)<<i for i,w in enumerate(wb))
        if v not in seen:
            forms.append(f); seen |= {x^v for x in seen}
    assert len(forms)==r
    assert {x for x in W if not any(dot(f,x) for f in forms)}==I
    U=[]; s=set(I)
    for x in sorted(E):
        if x not in s: U.append(x); s |= {y^x for y in s}
    assert len(U)==t and s==E
    return forms,U

def all_affine(d):
    V=set(range(1<<d)); subs={frozenset({0})}; todo=list(subs)
    while todo:
        W=todo.pop()
        for x in V-W:
            S=W|frozenset(y^x for y in W)
            if S not in subs: subs.add(S); todo.append(S)
    cosets=set()
    for W in subs:
        for x in V: cosets.add(frozenset(y^x for y in W))
    return sorted(cosets,key=lambda s:(len(s),sorted(s)))

def main():
    start=perf_counter(); counts=Counter()
    # Exhaustive affine supports and target linear subspaces in dimension <=4.
    for d in range(1,5):
        A=all_affine(d); Es=[s for s in A if 0 in s]
        for E in Es:
            for S in A:
                if not S&E: continue
                x0=min(S&E); W={x^x0 for x in S}
                forms,U=repair(W,E,d); Uspan=span(U)
                for x in range(1<<d):
                    n=sum((x^u in W and all(dot(f,x^u)==0 for f in forms)) for u in Uspan)
                    assert n==int(x in E)
                    counts['external_assignments']+=1
                counts['affine_repairs']+=1
    # Exhaustive lists of up to three affine supports in dimensions 2 and 3.
    # For exact XOR targets, compute covering probabilities without floating point.
    for d in (2,3):
        A=all_affine(d); Eset={s for s in A if 0 in s}
        masks=[sum(1<<x for x in S) for S in A]
        targets={sum(1<<x for x in E):E for E in Eset}
        for k in (1,2,3):
            for inds in combinations_with_replacement(range(len(A)),k):
                mask=0
                for i in inds: mask^=masks[i]
                counts['xor_lists']+=1
                if mask not in targets: continue
                E=targets[mask]; cover=Counter(next(j for j,i in enumerate(inds) if x in A[i]) for x in E)
                for j,v in cover.items():
                    t=dimension(E)-dimension(E&A[inds[j]])
                    assert Fraction(v,len(E))<=Fraction(1,2**t)
                    counts['coverage_bounds']+=1
                counts['exact_targets']+=1
    # Real local affine constraints on path 0--1--2, one external bit each,
    # one old bit per edge. Test translated equations + subtree sums + broadcast.
    rng=Random(1701); E={0,7}; masks=(0b001,0b010,0b100)
    for _ in range(3000):
        eq=[[(rng.randrange(8),rng.randrange(2)) for _ in range(rng.randrange(1,4))] for v in range(3)]
        def local(v,x,z):
            zz=((z&1) if v in (0,1) else 0) | ((z&2) if v in (1,2) else 0)
            data=((x>>v)&1)|(zz<<1)
            return all(dot(f,data)==c for f,c in eq[v])
        witnesses={x:[z for z in range(4) if all(local(v,x,z) for v in range(3))] for x in range(8)}
        S={x for x,zs in witnesses.items() if len(zs)%2}
        if not E&S: continue
        x0=min(E&S); z0=witnesses[x0][0]; W={x^x0 for x in S}
        forms,U=repair(W,E,3); rr=1<<len(forms); uu=list(span(U))
        for x in range(8):
            n=0
            for u0,u1 in product(uu,repeat=2):
                if u0!=u1: continue # middle vertex checks broadcast equality
                xx=x^u0
                contributions=[sum(dot(f,xx&m)<<j for j,f in enumerate(forms)) for m in masks]
                for h0,h1 in product(range(rr),repeat=2):
                    if h0!=contributions[0] or h1!=(h0^contributions[1]) or h1!=contributions[2]: continue
                    for z in range(4):
                        n+=all(local(v,xx^x0,z^z0) for v in range(3))
            assert n==int(x in E)
            counts['local_network_assignments']+=1
        counts['local_network_repairs']+=1
    # Large leakage at small log k: partition nonzero residuals by first 1.
    for d in range(1,13):
        for x in range(1<<d):
            k=1+sum((x&((1<<(i+1))-1))==(1<<i) for i in range(d))
            assert k%2==int(x==0)
            counts['chain_counterexample_assignments']+=1
    print(dict(counts)); print(f'{perf_counter()-start:.3f} seconds')
if __name__=='__main__': main()
