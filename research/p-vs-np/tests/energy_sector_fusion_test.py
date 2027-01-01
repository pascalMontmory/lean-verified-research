"""Exact tests for single-sector fusion of affine occupations. Python stdlib."""
from itertools import product
from collections import Counter
from random import Random
from time import perf_counter
from fractions import Fraction


def affine_bits(x,y,z):
    return (z, x ^ z, y ^ z, 1 ^ x ^ y ^ z)


def energy(bits):
    # Doubled energies: occupation of exactly one of modes 2j and 2j+1.
    occ = [2*j+b for j,b in enumerate(bits)]
    return sum(2*i+1 for i in occ)


def direct(gates, xs):
    v = list(xs)
    for op,a,b in gates:
        v.append((v[a] & v[b]) if op=='AND' else (v[a] ^ v[b]))
    return v[-1]


def check(n,gates):
    # All gate outputs are now independent variables, not evaluated.
    g=sum(op=='AND' for op,_,_ in gates)
    t=n+len(gates)
    m=4*g+2*t
    baseline=2*m*m-m
    target=baseline+2*(g+t)
    hist=Counter()
    count=0
    accepted=0
    seen=set()
    odd_by_prefix=Counter()
    prefix_ref=Counter()
    for v in product((0,1), repeat=n+len(gates)):
        if v[-1]!=1:
            continue
        bits=[p for b in v for p in (b,1^b)]
        violations=0
        affine_ok=True
        for i,(op,a,b) in enumerate(gates):
            x,y,z=v[a],v[b],v[n+i]
            if op=='XOR':
                affine_ok &= z == (x^y)
            else:
                violations += z ^ (x&y)
                bits.extend(affine_bits(x,y,z))
        if not affine_ok:
            continue
        assert tuple(bits) not in seen
        seen.add(tuple(bits))
        E=energy(bits)
        assert len(bits)==m and E==target+4*violations
        hist[E]+=1
        count+=1
        if E==target:
            accepted+=1
            odd_by_prefix[v[:1]]+=1
    for xs in product((0,1),repeat=n):
        prefix_ref[xs[:1]]+=direct(gates,xs)
    assert accepted==sum(prefix_ref.values())
    assert hist[target]==accepted
    assert odd_by_prefix==+prefix_ref
    assert all(e>=target and (e-target)%4==0 for e in hist)
    # Coefficient in F2 and dyadic residue modulo Z: distinguish 0 from 1/2.
    for eps in (Fraction(-1,8), Fraction(0), Fraction(1,8)):
        residue=(Fraction(hist[target],2)+eps)%1
        decoded=int(Fraction(1,4)<residue<Fraction(3,4))
        assert decoded==accepted%2
    return count,accepted,len(hist)


def main():
    start=perf_counter()
    for x,y,z in product((0,1),repeat=3):
        assert sum(affine_bits(x,y,z))==1+2*(z^(x&y))
    # Two local energies can compensate under naive summation.
    assert sum((0,2))==sum((1,1)) and (0,2)!=(1,1)
    # Exhaust all two-gate circuits with 2 inputs, both AND and XOR.
    circuits=assignments=solutions=sectors=0
    for op0,op1,a,b,c,d in product(('AND','XOR'),('AND','XOR'),range(2),range(2),range(3),range(3)):
        v=check(2,[(op0,a,b),(op1,c,d)])
        circuits+=1; assignments+=v[0]; solutions+=v[1]; sectors+=v[2]
    rng=Random(20270101)
    for _ in range(400):
        n=rng.randrange(2,5)
        gates=[]
        for i in range(rng.randrange(1,7)):
            gates.append((rng.choice(('AND','XOR')),rng.randrange(n+i),rng.randrange(n+i)))
        v=check(n,gates)
        circuits+=1; assignments+=v[0]; solutions+=v[1]; sectors+=v[2]
    print(f'local=8 circuits={circuits} affine_assignments={assignments} valid_traces={solutions} occupied_sectors={sectors} elapsed={perf_counter()-start:.3f}s')

if __name__=='__main__':
    main()
