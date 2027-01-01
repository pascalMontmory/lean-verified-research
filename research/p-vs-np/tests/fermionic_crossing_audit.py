# SPDX-License-Identifier: Apache-2.0
# Exact independent finite checks for geometry.md §3 (Gajesh, 6cec711c...).
from itertools import combinations
from functools import lru_cache
from math import comb
from random import Random
from time import perf_counter

# Doubled energy avoids half-integer arithmetic.
def energy(I): return sum(2*i+1 for i in I)
def states(H):
    out=[]
    def go(I,start,rem):
        out.append(I)
        for i in range(start,(rem+1)//2): go(I+(i,),i+1,rem-(2*i+1))
    go((),0,H)
    return out

def bc(n,i):
    if n<0: n=i-n-1 # sign irrelevant modulo 2
    return int(i>=0 and i&n==i)

def det2(A):
    A=[sum((x&1)<<j for j,x in enumerate(row)) for row in A]
    for i in range(len(A)):
        k=next((k for k in range(i,len(A)) if A[k]>>i&1),None)
        if k is None: return 0
        A[i],A[k]=A[k],A[i]
        for k in range(i+1,len(A)):
            if A[k]>>i&1: A[k]^=A[i]
    return 1

# Independent literal normal-order expansion in square-zero commuting symbols.
@lru_cache(None)
def direct(I,A,B):
    As,Bs=set(A),set(B)
    allowed=[(0,j) for j in A]+[(1,j) for j in B]
    cur={frozenset()}
    for i in I:
        nxt=set()
        for used in cur:
            for k,j in allowed:
                x=(k,j)
                if x not in used and bc(j if k==0 else -j-1,i):
                    new=used|{x}
                    if new in nxt: nxt.remove(new)
                    else: nxt.add(new)
        cur=nxt
    result=0
    for used in cur:
        C={j for k,j in used if k==0}; D={j for k,j in used if k==1}
        if not (C & (Bs-D)) and (Bs-D)|C==As: result^=1
    return result

def pfmat(rows,A,B,add,mul,zero,one):
    # rows[i][(kind,mode)]: arbitrary coefficients in a char-2 ring.
    A,B=set(A),set(B); r=len(rows)
    forced=[(0,j) for j in sorted(A-B)]+[(1,j) for j in sorted(B-A)]
    d=len(forced); n=r+d
    if n%2: return None
    mat=[[zero for _ in range(n)] for _ in range(n)]
    for i in range(r):
        for j in range(i):
            v=zero
            for k in A&B:
                v=add(v,add(mul(rows[i][0,k],rows[j][1,k]),mul(rows[i][1,k],rows[j][0,k])))
            mat[i][j]=mat[j][i]=v
        for k,t in enumerate(forced): mat[i][r+k]=mat[r+k][i]=rows[i][t]
    return mat

def scalar_pf(I,A,B):
    rows=[{(kind,j):bc(j if kind==0 else -j-1,i) for kind,S in [(0,A),(1,B)] for j in S} for i in I]
    mat=pfmat(rows,A,B,lambda x,y:x^y,lambda x,y:x&y,0,1)
    return 0 if mat is None else det2(mat) # Pf^2=det, F2

# Exact bivariate polynomials over F2, monomial-set representation.
Z=frozenset(); O=frozenset({(0,0)})
def add(a,b):return a^b
def mul(a,b):
    c=set()
    for i,j in a:
        for k,l in b:
            m=(i+k,j+l)
            if m in c:c.remove(m)
            else:c.add(m)
    return frozenset(c)
def pfpoly(mat):
    if mat is None:return Z
    @lru_cache(None)
    def pf(mask):
        if not mask:return O
        i=(mask&-mask).bit_length()-1; rem=mask^(1<<i); result=Z
        for j in range(i+1,len(mat)):
            if rem>>j&1 and mat[i][j]:result=add(result,mul(mat[i][j],pf(rem^(1<<j))))
        return result
    return pf((1<<len(mat))-1)

def psum(values):
    out=Z
    for v in values:out=add(out,v)
    return out

def berkowitz(mat):
    # Coefficients of det(tI-mat), decreasing powers, in characteristic 2.
    n=len(mat)
    if n==0:return [O]
    B=[row[1:] for row in mat[1:]]
    v=[row[0] for row in mat[1:]]; R=mat[0][1:]
    c=[O,mat[0][0]]
    for _ in range(n-1):
        c.append(psum(mul(x,y) for x,y in zip(R,v)))
        v=[psum(mul(x,y) for x,y in zip(row,v)) for row in B]
    p=berkowitz(B)
    return [psum(mul(c[i-j],p[j]) for j in range(min(i,len(p)-1)+1)) for i in range(n+1)]

def pf_by_det(mat):
    if mat is None:return Z
    d=berkowitz(mat)[-1]
    assert all(i%2==0 and j%2==0 for i,j in d)
    return frozenset((i//2,j//2) for i,j in d)

def minor(K,I):return det2([[bc(k,i) for i in I] for k in K])
def inverse_direct(H,I,A,B):
    ss=[J for J in states(H) if len(J)==len(I)]
    out={}
    for J in ss:
        c=0
        for K in ss:c^=minor(K,I)&minor(K,J)
        if c and direct(J,A,B):out[energy(J)]=out.get(energy(J),0)^1
    return {k:v for k,v in out.items() if v}

def inverse_poly(H,I,A,B):
    M=(H-1)//2;r=len(I)
    rows=[]
    for i in I:
        row={}
        for kind,S in [(0,A),(1,B)]:
            for j in S:
                row[kind,j]=frozenset((k,l) for k in range(M+1) for l in range(M+1)
                    if bc(k,i) and bc(k,l) and bc(j if kind==0 else -j-1,l))
        rows.append(row)
    mat=pfmat(rows,A,B,add,mul,Z,O)
    p=pf_by_det(mat);assert p==pfpoly(mat)
    out={}
    for k,j in p:
        if 2*k+r<=H and 2*j+r<=H:out[2*j+r]=out.get(2*j+r,0)^1
    return {k:v for k,v in out.items() if v}

@lru_cache(None)
def coeff(I,A,B,b):
    return direct(I,A,B) if energy(A)-energy(B)==2*b+energy(I) else 0

def crossing(I,J,A,B,s):
    hi,hj=energy(I),energy(J); L=(hi+hj)//2-1
    left=right=0
    for a in range(L+1):
        if not bc(L,a):continue
        bi=-s-1-L+a; bj=s-a
        mid=energy(B)+hj+2*bj
        if mid>=0:
            for C in states(mid):
                if energy(C)==mid:left^=coeff(I,A,C,bi)&coeff(J,C,B,bj)
        mid=energy(B)+hi+2*bi
        if mid>=0:
            for C in states(mid):
                if energy(C)==mid:right^=coeff(J,A,C,bj)&coeff(I,C,B,bi)
    target=det2([[bc(i+j,i) for j in J] for i in I]) if A==B else 0
    assert left^right==target,(I,J,A,B,s,left,right,target)

def main():
    t=perf_counter(); rng=Random(139); n0=n1=n2=n3=0
    small=states(8)
    for I in small:
        for A in small:
            for B in small:
                assert direct(I,A,B)==scalar_pf(I,A,B),(I,A,B)
                n0+=1
    for H in range(1,17):
        ss=states(H)
        # Verify restricted compound Pascal is involutory, and C inverse.
        for r in range(1,5):
            S=[I for I in ss if len(I)==r]
            for I in S:
                for J in S:
                    assert sum(minor(I,K)*minor(K,J) for K in S)%2==(I==J)
                    n1+=1
        for _ in range(35):
            I=rng.choice(ss); A=rng.choice(states(16));B=rng.choice(states(16))
            assert inverse_direct(H,I,A,B)==inverse_poly(H,I,A,B),(H,I,A,B)
            n2+=1
    # Exhaustive small crossing, then wider randomized energies and shifts.
    S=[I for I in states(5) if I]; T=states(5)
    for I in S:
        for J in S:
            if len(I)!=len(J):continue
            for A in T:
                for B in T:
                    for s in [-2,-1,0,1,2]:crossing(I,J,A,B,s);n3+=1
    for _ in range(500):
        I=rng.choice([I for I in states(12) if I]); J=rng.choice([J for J in states(12) if len(J)==len(I)])
        A=rng.choice(states(10));B=rng.choice(states(10));crossing(I,J,A,B,rng.randrange(-4,5));n3+=1
    print(dict(normal=n0,pascal=n1,filtered_inverse=n2,crossing=n3,seconds=round(perf_counter()-t,3)))
if __name__=='__main__':main()
