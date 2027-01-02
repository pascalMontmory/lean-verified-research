#!/usr/bin/env python3
"""Exact finite tests for centered decoding of dyadic subset sums.
Tests do not prove the asymptotic concentration lemma. Python standard library.
"""
from itertools import product
from fractions import Fraction
from math import comb


def centered_residue(x, q):
    return (x + q//2) % q - q//2


def rank_q(A):
    A = [list(map(Fraction, row)) for row in A]
    r = 0
    for j in range(len(A[0])):
        p = next((i for i in range(r,len(A)) if A[i][j]),None)
        if p is None: continue
        A[r], A[p] = A[p], A[r]
        v = A[r][j]
        A[r] = [x/v for x in A[r]]
        for i in range(r+1,len(A)):
            v = A[i][j]
            if v: A[i] = [a-v*b for a,b in zip(A[i],A[r])]
        r += 1
    return r


def inspect(M,q):
    n = len(M)
    assert q >= 2 and q & (q-1) == 0
    E = [[centered_residue(M[i][j]-(q//2)*(i==j),q) for j in range(n)] for i in range(n)]
    offset2 = [sum(E[i][j] for i in range(n)) for j in range(n)]
    good = 0
    recovered = set()
    all_sums = set()
    for bits in product((0,1), repeat=n):
        y = tuple(sum(bits[i]*M[i][j] for i in range(n))%q for j in range(n))
        all_sums.add(y)
        # Work in units of 1/(2q), so the center offset is integral.
        z = [(2*y[j]-offset2[j])%(2*q) for j in range(n)]
        noise2 = [sum((2*bits[i]-1)*E[i][j] for i in range(n)) for j in range(n)]
        assert all((z[j]-q*bits[j]-noise2[j])%(2*q)==0 for j in range(n))
        decoded = tuple(int(q//2 < t < 3*q//2) for t in z)
        if all(2*abs(t)<q for t in noise2):
            assert decoded == bits
            assert y not in recovered
            recovered.add(y)
            good += 1
    r = rank_q(M)
    assert good <= len(all_sums) <= min(2**n,q**r)
    # Deterministic alternative: any subset sums on m rows are distinct
    # if m*epsilon < 1/2. Test the largest such prefix.
    em = max(abs(e) for row in E for e in row)
    m = n if not em else min(n,(q-1)//(2*em))
    prefix = {tuple(sum(b[i]*M[i][j] for i in range(m))%q for j in range(n))
              for b in product((0,1),repeat=m)}
    assert len(prefix)==2**m
    return good,len(all_sums),r,em


def run():
    cases = count = 0
    # Exhaustive perturbations for n=2; arbitrary integer shifts do not change residues.
    for e in product((-1,0,1),repeat=4):
        q=16;n=2
        M=[[q//2*(i==j)+e[2*i+j] for j in range(n)] for i in range(n)]
        a=inspect(M,q)
        M2=[[M[i][j]+q*((-1)**(i+j))*10**12*(i+j+1) for j in range(n)] for i in range(n)]
        b=inspect(M2,q)
        assert a[:2]==b[:2] and a[3]==b[3]
        cases+=2;count+=2*2**n
    # Same-sign errors: centering essential, not a claim that every word is decoded.
    n=8;q=8
    M=[[q//2*(i==j)+1 for j in range(n)] for i in range(n)]
    a=inspect(M,q)
    assert a[0]==sum(comb(n,k) for k in (3,4,5))==182
    cases+=1;count+=2**n
    print('biased errors: guaranteed words',a[0],'/',2**n)
    # Rank-one counterexample from prior session with exponentially large h in D.
    # A_ij=(1/2)*B^(i-j), with exact common denominator q=2*B^(n-1).
    for n in (2,4,8,12):
        for ell in (2,4,8):
            B=2**ell;q=2*B**(n-1)
            M=[[B**(n-1+i-j) for j in range(n)] for i in range(n)]
            a=inspect(M,q)
            assert a[2]==1 and a[3]==q//(2*B)
            if 2*B>2*n: assert a[0]==2**n
            cases+=1;count+=2**n
    # Explicit sum of signed rank-one terms, with different denominators.
    # Exact half-identity plus tiny alternating perturbation, and a negative term.
    for n in (3,5,8,12):
        q=2**10
        M=[[q//2*(i==j)+(-1)**(i+j) for j in range(n)] for i in range(n)]
        a=inspect(M,q)
        assert a[0]==2**n
        cases+=1;count+=2**n
        # Decomposition into n terms of denominator 2, one rank-one term of
        # denominator q, plus cancelling rank-one terms with smaller denominator.
        terms=[]
        for k in range(n):
            terms.append((2,[[int(i==j==k) for j in range(n)] for i in range(n)]))
        terms.append((q,[[(-1)**(i+j) for j in range(n)] for i in range(n)]))
        for sign in (-1,1): terms.append((4,[[sign*(i+1)*(j+1) for j in range(n)] for i in range(n)]))
        assert all(sum((q//d)*A[i][j] for d,A in terms)==M[i][j] for i in range(n) for j in range(n))
        assert a[1] <= 2**sum((d.bit_length()-1)*rank_q(A) for d,A in terms)
    print('cases:',cases,'; subset words checked:',count)
    print('all exact assertions passed')

if __name__=='__main__': run()
