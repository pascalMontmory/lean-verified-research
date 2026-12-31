# SPDX-License-Identifier: Apache-2.0
# Exact independent checks for partial character dualization of residual signs.
from itertools import product
import random, hashlib
import networkx as nx

def direct(A,d):
    q=len(d); r=len(A)
    return sum(all(sum(x[i]*A[i][j] for i in range(r))%3==d[j] for j in range(q)) for x in product((1,-1),repeat=r))

def mixed(A,d,S,b):
    q=len(d); M=1<<b; S=tuple(sorted(S)); T=tuple(j for j in range(q) if j not in S)
    I=[i for i,a in enumerate(A) if all(a[j]==0 for j in T)]
    J=[i for i in range(len(A)) if i not in I]
    total=0
    for y in product(range(3),repeat=len(S)):
        dot=[sum(y[k]*a[j] for k,j in enumerate(S))%3 for a in A]
        z=sum(dot[i]==0 for i in I)
        if z>=b: continue
        w=(-1)**(len(I)-z)*(1<<z)
        phase=-sum(y[k]*d[j] for k,j in enumerate(S))
        for x in product((1,-1),repeat=len(J)):
            if all(sum(x[k]*A[i][j] for k,i in enumerate(J))%3==d[j] for j in T):
                e=(phase+sum(x[k]*dot[i] for k,i in enumerate(J)))%3
                total+=w*(1,0,-1)[e]
    return total*pow(3,-len(S),M)%M

def cut(A,q):
    r=len(A); G=nx.DiGraph(); G.add_nodes_from(['s','t']); inf=r+2*q+1
    for i,a in enumerate(A):
        G.add_edge('s',('i',i),capacity=1)
        for j,v in enumerate(a):
            if v: G.add_edge(('i',i),('j',j),capacity=inf)
    for j in range(q): G.add_edge(('j',j),'t',capacity=2)
    val,(L,R)=nx.minimum_cut(G,'s','t')
    S={j for j in range(q) if ('j',j) in L}
    return val,S

def cost(A,S):
    return len(A)-sum(all(j in S or not v for j,v in enumerate(a)) for a in A)+2*len(S)

def cols(q,edges):
    return [tuple((int(j==u)-int(j==v))%3 for j in range(q)) for u,v in edges]

def dp(A,d,b):
    q=len(d); M=1<<b; counts={(0,)*q:1}
    for a in A:
        out={}
        for v,c in counts.items():
            for x in (1,-1):
                w=tuple((u+x*z)%3 for u,z in zip(v,a))
                out[w]=(out.get(w,0)+c)%M
        counts=out
    return counts.get(tuple(d),0)

def pinned(q,edges):
    C=cols(q,edges); return C[1:],tuple(-x%3 for x in C[0])

rng=random.Random(20261231); cases=checks=cuts=0
for _ in range(120):
    q=rng.randrange(1,5); r=rng.randrange(0,8)
    A=[tuple(rng.randrange(3) for _ in range(q)) for _ in range(r)]
    d=tuple(rng.randrange(3) for _ in range(q)); N=direct(A,d); cases+=1
    sets=[{j for j in range(q) if mask>>j&1} for mask in range(1<<q)]
    for S in sets:
        for b in (1,2,4):
            assert mixed(A,d,S,b)==N%(1<<b); checks+=1
    val,S=cut(A,q); assert val==cost(A,S)==min(cost(A,T) for T in sets); cuts+=1
# A dense zone plus a sparse zone: a proper subset strictly beats both extremes.
A=cols(8,[(0,1)]*12+[(2,3),(4,5),(6,7)])
val,S=cut(A,8); assert val==7 and val<min(cost(A,set()),cost(A,set(range(8))))
# Base graph has exactly six proper 3-colorings. Parallel paths have the same residual columns.
dense=0
for q in range(3,8):
    base=[(0,1),(0,2),(1,2)]+[(u,v) for v in range(3,q) for u in (0,1)]
    for t in (2,3,4,8):
        edges=[e for e in base for _ in range(t)]
        A,d=pinned(q,edges)
        for b in (1,3):
            a=mixed(A,d,set(range(q)),b); assert a==dp(A,d,b)
            if b==1: assert a==1
            dense+=1
# Four-regular cycle squares, one wrap edge pinned; all other constraints high-degree.
regular=0
for q in (6,9,12):
    E={tuple(sorted((i,(i+k)%q))) for i in range(q) for k in (1,2)}
    assert len(E)==2*q
    pin=(0,q-1); E.remove(pin); A,d=pinned(q,[pin]+sorted(E)); r=len(A)
    v,S=cut(A,q); assert v==r
    # No hybrid with optimally packed ternary values reaches r/2.
    for mask in range(1<<q):
        S={j for j in range(q) if mask>>j&1}; s=len(S)
        j=r-sum(all(k in S or not x for k,x in enumerate(a)) for a in A)
        packed=j+(3**s-1).bit_length()
        assert 2*packed>r
    # Count 3-colorings of E without brute force over all sign choices.
    def count(pref):
        if len(pref)==q: return 1
        i=len(pref); return sum(count(pref+[c]) for c in range(3) if all(pref[j]!=c for j in range(i) if (j,i) in E))
    assert count([])==6
    if q<=9: assert direct(A,d)%2==1
    assert mixed(A,d,set(range(q)),1)==1
    regular+=1
print(f'Random systems: {cases}; exact modular comparisons: {checks}; min-cut checks: {cuts}')
print(f'Dense family: {dense} independent DP comparisons; regular family: {regular} cases; mixed strict saving: 15 -> 7 bits')
