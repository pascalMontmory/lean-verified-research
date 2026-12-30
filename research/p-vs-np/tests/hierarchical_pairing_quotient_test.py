# SPDX-License-Identifier: Apache-2.0
# Exact finite checks of hierarchical quotient DP; no asymptotic tests.
import itertools as it
import random
from collections import defaultdict

def blocks(j, pairs):
    lev=[]; maps=[]
    for d in range(j+1):
        keys=[(r,p) for r in range(2) for p in range(1<<d)]
        parent={k:k for k in keys}
        def root(x):
            while parent[x]!=x:
                parent[x]=parent[parent[x]]; x=parent[x]
            return x
        for a,b in pairs:
            x=root((a[0],a[1]>>(j-d))); y=root((b[0],b[1]>>(j-d)))
            parent[x]=y
        groups=defaultdict(list)
        for k in keys: groups[root(k)].append(k)
        lev.append(list(groups.values()))
        maps.append({k:i for i,g in enumerate(lev[-1]) for k in g})
    return lev,maps

def solve(j,pairs,rules,roots,h):
    lev,maps=blocks(j,pairs); tables={}
    for d in range(j,-1,-1):
        for i,C in enumerate(lev[d]):
            table={}
            for states in it.product(range(2),repeat=len(C)):
                out=[0]*(h+1)
                for rr in it.product(*(rules[d,s] for s in states)):
                    w=1; exp=0; emitted={}; next_states={}
                    for (r,p),(kids,v,e) in zip(C,rr):
                        w*=v; exp+=e
                        if d==j: emitted[r,p]=kids
                        else:
                            next_states[r,2*p]=kids[0]; next_states[r,2*p+1]=kids[1]
                    if exp>h or not w: continue
                    if d==j:
                        if any(emitted[a]!=emitted[b] for a,b in pairs if a in emitted): continue
                        out[exp]+=w
                    else:
                        children={maps[d+1][k] for k in next_states}
                        v=[0]*(h+1);v[exp]=w
                        for c in sorted(children):
                            # This also checks that no child block straddles two parents.
                            args=tuple(next_states[k] for k in lev[d+1][c])
                            v=mul(v,tables[d+1,c][args],h)
                        out=[x+y for x,y in zip(out,v)]
                table[states]=out
            tables[d,i]=table
    v=[1]+[0]*h
    for i,C in enumerate(lev[0]):
        v=mul(v,tables[0,i][tuple(roots[r] for r,p in C)],h)
    return v

def mul(a,b,h):
    out=[0]*(h+1)
    for i,x in enumerate(a):
        for k,y in enumerate(b[:h+1-i]):out[i+k]+=x*y
    return out

def enumerate_tree(d,j,s,rules):
    for kids,w,e in rules[d,s]:
        if d==j: yield (kids,),w,e
        else:
            for a,x,p in enumerate_tree(d+1,j,kids[0],rules):
                for b,y,q in enumerate_tree(d+1,j,kids[1],rules):
                    yield a+b,w*x*y,e+p+q

def brute(j,pairs,rules,roots,h):
    out=[0]*(h+1)
    aa=list(enumerate_tree(0,j,roots[0],rules)); bb=list(enumerate_tree(0,j,roots[1],rules))
    for (a,x,p),(b,y,q) in it.product(aa,bb):
        if p+q<=h and all((a,b)[r][u]==(a,b)[s][v] for (r,u),(s,v) in pairs):out[p+q]+=x*y
    return out

def reverse(x,j):
    return int(f'{x:0{j}b}'[::-1],2) if j else 0

def run():
    rng=random.Random(301220261433); cases=0;coeffs=0
    for j in range(3):
        for k in range(40):
            rules={(d,s):[((rng.randrange(2),rng.randrange(2)) if d<j else rng.randrange(2),rng.randint(-3,3),rng.randrange(2)) for _ in range(2)] for d in range(j+1) for s in range(2)}
            roots=[rng.randrange(2) for _ in range(2)]
            if k%4==0:pairs=[((0,p),(1,p)) for p in range(1<<j)]
            elif k%4==1:pairs=[((0,p),(1,reverse(p,j))) for p in range(1<<j)]
            else:
                ports=list(it.product(range(2),range(1<<j)));rng.shuffle(ports)
                pairs=list(zip(ports[::2],ports[1::2]))[:rng.randrange((1<<j)+1)]
            h=2*((1<<(j+1))-1)
            a=solve(j,pairs,rules,roots,h);b=brute(j,pairs,rules,roots,h)
            assert a==b,(j,k,a,b)
            cases+=1;coeffs+=len(a)
    widths=0
    for j in range(1,11):
        for perm in (lambda p:p,lambda p:reverse(p,j)):
            pairs=[((0,p),(1,perm(p))) for p in range(1<<j)]
            lev,maps=blocks(j,pairs)
            for d,groups in enumerate(lev):
                w=max(map(len,groups));target=2 if perm(1)==1 and (j>1) else None
                # Explicit identity vs reversal (j=1 coincide).
                is_id=all(perm(p)==p for p in range(1<<j))
                assert w==(2 if is_id else 2**(min(d,j-d)+1)),(j,d,w)
                if d: assert all(len({maps[d-1][r,p//2] for r,p in g})==1 for g in groups)
                widths+=1
    print(f'{cases} exact networks, {coeffs} coefficient comparisons, {widths} layer width checks; PASS')
if __name__=='__main__':run()
