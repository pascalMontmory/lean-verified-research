# SPDX-License-Identifier: Apache-2.0
"""Exact checks for integral replica sectors; no Lean or source theorem validation."""
from itertools import product
from random import Random
import json
from functools import lru_cache

rng = Random(20261231)

def matmul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]

def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]

def zero(n,m):
    return [[0]*m for _ in range(n)]

def add(a,b):
    return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]

def trace(a):
    return sum(a[i][i] for i in range(len(a)))

def kron(a):
    n,m=len(a),len(a[0])
    return [[a[i][k]*a[j][l] for k,l in product(range(m),repeat=2)] for i,j in product(range(n),repeat=2)]

@lru_cache(None)
def basis(n):
    pairs=list(product(range(n),repeat=2))
    c=[(i,j) for i in range(n) for j in range(i,n)]
    e=[(i,j) for i in range(n) for j in range(i+1,n)]
    # Columns C=e_ij, A=e_ji-e_ij; inverse rows C*=e^ij+e^ji, A*=e^ji.
    U=[[int(p==ij) for ij in c]+[int(p==(j,i))-int(p==(i,j)) for i,j in e] for p in pairs]
    V=[[int(p==(i,j) or p==(j,i)) for p in pairs] for i,j in c]+[[int(p==(j,i)) for p in pairs] for i,j in e]
    assert matmul(U,V)==eye(n*n)==matmul(V,U)
    return U,V,len(c)

def transform(a):
    n,m=len(a),len(a[0]); U,_,s_m=basis(m); _,V,s_n=basis(n)
    b=matmul(matmul(V,kron(a)),U)
    assert all(x==0 for row in b[:s_n] for x in row[s_m:])
    return b, [r[:s_m] for r in b[:s_n]], [r[:s_m] for r in b[s_n:]], [r[s_m:] for r in b[s_n:]]

def verify_chain(arr):
    # arr = [A1,...,Al], column convention Al ... A1.
    first=len(arr[0][0]); last=len(arr[-1]); _,_,s0=basis(first); _,_,sL=basis(last)
    p=eye(first); pp=eye(first*first); S=eye(s0); E=eye(first*first-s0); C=zero(first*first-s0,s0)
    for a in arr:
        p=matmul(a,p)
        b,s,c,e=transform(a)
        pp=matmul(b,pp)
        C=add(matmul(c,S),matmul(e,C)); S=matmul(s,S); E=matmul(e,E)
    ref,rs,rc,re=transform(p)
    assert pp==ref and (S,C,E)==(rs,rc,re)
    # Explicit sum over the only allowed sector switch positions.
    switch=zero(last*last-sL,s0)
    blocks=[transform(a)[1:] for a in arr]
    for j in range(len(arr)):
        q=eye(s0)
        for s,c,e in blocks[:j]: q=matmul(s,q)
        q=matmul(blocks[j][1],q)
        for s,c,e in blocks[j+1:]: q=matmul(e,q)
        switch=add(switch,q)
    assert C==switch
    if first==last:
        P=trace(p)
        assert P*P==trace(S)+trace(E)
        assert (P*(P-1))%4==(trace(S)+trace(E)-P)%4
        return True
    return False

# Pair contraction with bridge quotient.
def bridge_orientations(n,edges):
    adj=[[] for _ in range(n)]
    for e,(u,v,d) in enumerate(edges):
        adj[u].append((v,e)); adj[v].append((u,e))
    def reach(start,excluded):
        seen={start}; stack=[start]
        while stack:
            u=stack.pop()
            for v,e in adj[u]:
                if e not in excluded and v not in seen: seen.add(v); stack.append(v)
        return seen
    bridges={e for e,(u,v,d) in enumerate(edges) if v not in reach(u,{e})}
    # Root each connected component at its smallest vertex. Orient bridge away.
    roots={v:min(reach(v,set())) for v in range(n)}
    orient={}
    for e in bridges:
        u,v,d=edges[e]; orient[e]=(u,v) if roots[u] in reach(u,{e}) else (v,u)
    return adj,orient

def verify_graph(n,edges,tables):
    adj,orient=bridge_orientations(n,edges)
    widths=[d for u,v,d in edges]
    def eval_original(a):
        z=1
        for v in range(n): z*=tables[v][tuple(a[e] for _,e in adj[v])]
        return z
    P=sum(eval_original(a) for a in product(*(range(d) for d in widths)))
    diag=sum(eval_original(a)**2 for a in product(*(range(d) for d in widths)))
    states=[[(i,j) for i in range(d) for j in range(d) if e not in orient or i<=j] for e,d in enumerate(widths)]
    @lru_cache(None)
    def loc(v,labels):
        poss=[]
        for (_,e),(i,j) in zip(adj[v],labels):
            poss.append([(i,j),(j,i)] if e in orient and orient[e][0]==v and i!=j else [(i,j)])
        return sum(tables[v][tuple(a for a,b in l)]*tables[v][tuple(b for a,b in l)] for l in product(*poss))
    Z=0
    for a in product(*states):
        z=1
        for v in range(n):
            z*=loc(v,tuple(a[e] for _,e in adj[v]))
            if not z:break
        Z+=z
    assert Z==P*P and (Z-diag)%4==(P*P-diag)%4
    return len(orient)

bool2=[[[a,b],[c,d]] for a,b,c,d in product(range(2),repeat=4)]
chains=cycles=0
for aa in product(bool2,repeat=3):
    cycles+=verify_chain(aa); chains+=1
for _ in range(220):
    length=rng.randint(1,7); dims=[rng.randint(2,4) for _ in range(length+1)]
    if rng.randrange(2): dims[-1]=dims[0]
    aa=[[[rng.randint(-3,3) for _ in range(dims[i])] for _ in range(dims[i+1])] for i in range(length)]
    cycles+=verify_chain(aa); chains+=1

# Exhaustive Boolean path on two edges: endpoint tables and middle table.
path=[(0,1,2),(1,2,2)]
adj,_=bridge_orientations(3,path)
graphs=bridge_instances=0
for bits in product(range(2),repeat=8):
    tabs=[]; offset=0
    for v in range(3):
        args=list(product(range(2),repeat=len(adj[v])))
        tabs.append(dict(zip(args,bits[offset:offset+len(args)]))); offset+=len(args)
    bridge_instances+=verify_graph(3,path,tabs); graphs+=1
examples=[(4,[(0,1,2),(1,2,2),(2,3,2)]),(5,[(0,i,2) for i in range(1,5)]),(4,[(0,1,2),(1,2,2),(2,0,2),(2,3,2)]),(6,[(0,1,2),(1,2,2),(2,0,2),(2,3,2),(3,4,2),(4,5,2),(5,3,2)]),(4,[(0,1,3),(1,2,2),(2,3,4)]),(5,[(0,1,2),(0,1,2),(1,2,2),(3,4,2)]),(1,[])]
for n,edges in examples:
    adj,_=bridge_orientations(n,edges)
    for _ in range(20):
        tabs=[]
        for v in range(n):
            args=list(product(*(range(edges[e][2]) for _,e in adj[v])))
            tabs.append({a:rng.randint(-2,2) for a in args})
        bridge_instances+=verify_graph(n,edges,tabs); graphs+=1

# Exact junction leakage: evaluation on one antisymmetric and one canonical port.
f=lambda x,y:int(x==y)
g=lambda p,q:f(p[0],q[0])*f(p[1],q[1])
leak=g((1,0),(0,1))-g((0,1),(0,1))
assert leak==-1
# Identity cycle: both sectors survive mod 4.
_,s,c,e=transform(eye(2))
assert trace(s)==3 and trace(e)==1
print(json.dumps(dict(seed=20261231,chains=chains,closed_chains=cycles,graphs=graphs,bridge_instances=bridge_instances,junction_leak=leak,identity_cycle_symmetric=trace(s),identity_cycle_exterior=trace(e)),indent=2))
