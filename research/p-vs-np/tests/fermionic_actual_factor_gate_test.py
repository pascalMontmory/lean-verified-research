# SPDX-License-Identifier: Apache-2.0
# Exact restrictions of the untransformed J-side in geometry.md, equation (6).
from itertools import product, permutations
from math import comb
from functools import lru_cache

P = ((0,1,2,5),(0,1,3,4))
Q = ((0,1,4),(0,2,3))
R = ((0,1,6),(0,3,4))
S = ((0,1,8),(1,2,6))
def energy(a): return sum(2*i+1 for i in a)
def bin2(n,k): return comb(n,k)%2 if n>=0 else comb(k-n-1,k)%2

@lru_cache(None)
def raw_count(J,A,B):
    # Enumerate sets of insertions/deletions that send B to A, then bijections
    # from differentiated fields to distinct operators. No Pfaffian routine.
    a,b=set(A),set(B)
    common=sorted(a&b)
    required=[(0,j) for j in sorted(a-b)]+[(1,j) for j in sorted(b-a)]
    count=0
    for mask in range(1<<len(common)):
        ops=required+[(kind,j) for i,j in enumerate(common) if mask>>i&1 for kind in (0,1)]
        if len(ops)!=len(J): continue
        for perm in permutations(ops):
            count+=int(all(bin2(j if kind==0 else -j-1,i) for i,(kind,j) in zip(J,perm)))
    return count

def coeff(J,A,B,e):
    return raw_count(J,A,B)%2 if energy(A)-energy(B)==2*e+energy(J) else 0

def main():
    assert tuple(map(energy,(P[0],Q[0],R[0],S[0])))==(20,13,17,21)
    assert all(energy(t[0])==energy(t[1]) for t in (P,Q,R,S))
    # s=-12, L=19; a=0 or 2. C^{-1} acts on I, not J.
    assert all(comb(19,a)%2==1 for a in (0,2))
    def nand(x,y,z): return coeff(P[z],Q[x],R[y],-12)
    def copy(x,y,z): return coeff(P[x],Q[y],S[z],-14)
    for x,y,z in product(range(2),repeat=3):
        assert nand(x,y,z)==int(z==1-(x&y))
        assert copy(x,y,z)==int(x==y==z)
    for name,T,e in [('NAND',R,-12),('COPY',S,-14)]:
        counts=[raw_count(j,a,b) for j,a,b in product(P,Q,T)]
        print(name,'raw counts',counts,'parity',[x%2 for x in counts])
        assert all(any(coeff(i,b,a,-8+(-12-e)) for i,b in product(P,T)) for a in Q)
    # Derived recoders: P-Q and P-S are equality; P-R is disequality.
    def pq(p,q): return sum(copy(p,q,s) for s in range(2))
    def ps(p,s): return sum(copy(p,q,s) for q in range(2))
    def pr_not(p,r): return nand(1,r,p)
    def notp(p,pout): return sum(pq(p,q)*nand(q,1,pout) for q in range(2))
    def pr(p,r): return sum(notp(p,u)*pr_not(u,r) for u in range(2))
    def n_p(x,y,z): return sum(pq(x,q)*pr(y,r)*nand(q,r,z) for q,r in product(range(2),repeat=2))
    def c_p(x,y,z): return sum(pq(y,q)*ps(z,s)*copy(x,q,s) for q,s in product(range(2),repeat=2))
    for x,y in product(range(2),repeat=2):
        assert pq(x,y)==ps(x,y)==pr(x,y)==int(x==y)
        assert notp(x,y)==pr_not(x,y)==int(x!=y)
    for x,y,z in product(range(2),repeat=3):
        assert n_p(x,y,z)==int(z==1-(x&y))
        assert c_p(x,y,z)==int(x==y==z)
    # Explicit contraction with fan-out: XOR via four NANDs.
    for x,y,z in product(range(2),repeat=3):
        value=sum(c_p(x,xa,xb)*c_p(y,ya,yb)*n_p(xa,ya,t)*c_p(t,ta,tb)*n_p(xb,ta,u)*n_p(yb,tb,v)*n_p(u,v,z)
                  for xa,xb,ya,yb,t,ta,tb,u,v in product(range(2),repeat=9))
        assert value==int(z==(x^y))
    print('16 local entries, 4 nonzero left-sector checks, 20 recoder/typed-gate checks, 8 XOR contractions (4096 internal assignments): OK')
if __name__=='__main__': main()
