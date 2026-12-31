# SPDX-License-Identifier: Apache-2.0
# Exact tests of a complement-invariant junction construction.
from itertools import product, combinations
from collections import defaultdict, Counter
from random import Random
import json

def make(n, clauses, k):
    # Variables: reference 0, originals 1..n, auxiliaries n+1..n+m.
    ports=defaultdict(list); types=[]; edges=[]
    def node(t):
        types.append(t); return len(types)-1
    def factor(t, variables):
        v=node(t)
        for p,a in enumerate(variables): ports[a].append((v,p))
    for a in range(1,n+len(clauses)+1): factor('true',(0,a))
    for j,c in enumerate(clauses):
        for lit in c: factor('positive' if lit>0 else 'negative',(0,abs(lit),n+j+1))
    # Ensure even a zero-variable empty network has a port.
    if not ports[0]: factor('true',(0,))
    for a in range(n+len(clauses)+1):
        destinations=ports[a]
        count=len(destinations)+2*k
        path=[node('eq') for _ in range(count)]
        # Each copy node has external port 0, then path ports 1/2.
        for i in range(count-1): edges.append((path[i],2,path[i+1],1,0))
        for i,(v,p) in enumerate(destinations): edges.append((path[i],0,v,p,0))
        for h in range(k):
            i=len(destinations)+2*h
            edges.append((path[i],0,path[i+1],0,1<<h))
    return types,edges

def lift(types, edges, k):
    N=1<<k; ports=[{} for _ in range(len(types)*N)]
    for i,(v,p,w,q,h) in enumerate(edges):
        assert v!=w
        for g in range(N):
            a=v*N+g; b=w*N+(g^h); e=i*N+g
            assert p not in ports[a] and q not in ports[b]
            ports[a][p]=(e,b); ports[b][q]=(e,a)
    assert max(map(len,ports))<=3
    seen={0}; stack=[0]
    while stack:
        v=stack.pop()
        for e,w in ports[v].values():
            if w not in seen: seen.add(w);stack.append(w)
    assert len(seen)==len(ports)
    return [(types[v//N],tuple(e for p,(e,w) in sorted(ps.items()))) for v,ps in enumerate(ports)],len(edges)*N

def valid(t,b):
    if t=='eq': return len(set(b))<=1
    if t=='true': return True
    r,x,z=b
    return not ((z^r) and ((x^r) if t=='positive' else (1^(x^r))))

def solutions(nodes,E):
    parent=list(range(E))
    def root(a):
        while a!=parent[a]: parent[a]=parent[parent[a]];a=parent[a]
        return a
    for t,es in nodes:
        if t=='eq':
            for e in es[1:]: parent[root(e)]=root(es[0])
    classes=sorted({root(e) for e in range(E)}); ids={r:i for i,r in enumerate(classes)}
    assignment=[ids[root(e)] for e in range(E)]
    constraints={(t,tuple(assignment[e] for e in es)) for t,es in nodes if t!='eq'}
    masks=[sum(1<<e for e,a in enumerate(assignment) if a==i) for i in range(len(classes))]
    result=[]
    for a in product((0,1),repeat=len(classes)):
        if all(valid(t,tuple(a[i] for i in ix)) for t,ix in constraints):
            result.append(sum(m for b,m in zip(a,masks) if b))
    return result,len(classes)

def run():
    stats=Counter(); rng=Random(20261231)
    # Classify all truth tables of arity 3 after complement intersection.
    for t in range(256):
        S={x for x in range(8) if (t>>x)&1 and (t>>(7^x))&1}
        affine=all((a^b^c) in S for a in S for b in S for c in S)
        assert affine == (len(S)!=6)
        stats['local_tables']+=1;stats['nonaffine_tables']+=not affine
    forms=[(1,()),(1,((),)),(1,((1,),)),(1,((1,),(-1,)))]
    clauses=[(1,),(-1,),(2,),(-2,),(1,2),(1,-2),(-1,2),(-1,-2)]
    forms += [(2,c) for j in range(4) for c in combinations(clauses,j)]
    for _ in range(80):
        n=3; cs=[]
        for j in range(rng.randrange(6)):
            cs.append(tuple(i*rng.choice((-1,1)) for i in rng.sample(range(1,n+1),rng.randrange(n+1))))
        forms.append((n,tuple(cs)))
    for n,cs in forms:
        counts=[sum(not any((a[abs(l)-1]==(l>0)) for l in c) for c in cs) for a in product((0,1),repeat=n)]
        sat=counts.count(0); expected=2*sum(1<<u for u in counts)
        for k in range(3):
            nodes,E=lift(*make(n,cs,k),k);sol,m=solutions(nodes,E)
            assert m==1+n+len(cs)
            assert len(sol)==expected
            full=(1<<E)-1; S=set(sol)
            assert all(x^full in S for x in sol)
            assert sum((x^full) in S for x in sol)==expected
            assert (expected*(expected-1)-expected)%4==0
            assert (expected//2)%2==sat%2
            # Independently enumerate all masks for small instances.
            if len(sol)<=128 and k<=1:
                C=Counter(x^y for x in sol for y in sol if x!=y)
                assert C[full]==expected and (sum(C.values())-C[full])%4==0
                stats['ordered_pairs']+=sum(C.values());stats['mask_histograms']+=1
            # independent exhaustive edge labels on tiny networks
            if E<=13:
                brute=[x for x in range(1<<E) if all(valid(t,tuple((x>>e)&1 for e in es)) for t,es in nodes)]
                assert set(brute)==S;stats['edge_assignments']+=1<<E
            stats['lifted_networks']+=1;stats['accepted_edge_labelings']+=len(sol)
            stats['max_edges']=max(stats['max_edges'],E)
    stats['formulas']=len(forms)
    print(json.dumps(stats,sort_keys=True))
def orbit_tests():
    rng=Random(139); stats=Counter()
    def evaluate(a,b,shifts,k):
        m=len(shifts); N=1<<k
        # All edges run from the left to the right base vertex.
        P=Q=0
        for x in range(1<<(m*N)):
            w=1
            for g in range(N):
                u=sum(((x>>(i*N+g))&1)<<i for i in range(m))
                v=sum(((x>>(i*N+(g^h)))&1)<<i for i,h in enumerate(shifts))
                w*=a[u]*b[v]
            P+=w;Q+=w*w
        total=0; trivial=0
        for chi in range(N):
            switch=sum((((chi&h).bit_count()&1)<<i) for i,h in enumerate(shifts))
            for x in range(1<<m):
                for y in range(x+1,1<<m):
                    # At the right vertex swap only legs whose shift has chi=1.
                    flip=(x^y)&switch
                    q=a[x]*a[y]*b[x^flip]*b[y^flip]
                    total+=abs(q)&1
                    if chi==0: trivial+=abs(q)&1
        assert (P*P-Q-2*total)%4==0
        stats['orbit_networks']+=1;stats['orbit_labelings']+=1<<(m*N)
        stats['orbit_candidates']+=N*((1<<m)*((1<<m)-1)//2)
        return (P*P-Q)%4,2*trivial%4
    assert evaluate([1,0,0,1],[1]*4,[0,1],1)==(0,2)
    for k in range(3):
        for _ in range(50):
            m=rng.randrange(1,4); size=1<<m
            a=[rng.choice((-1,0,1)) for _ in range(size)]
            b=[rng.choice((-1,0,1)) for _ in range(size)]
            evaluate(a,b,[rng.randrange(1<<k) for _ in range(m)],k)
    print(json.dumps(stats,sort_keys=True))
if __name__=='__main__':
    run();orbit_tests()
