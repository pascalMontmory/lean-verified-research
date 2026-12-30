# SPDX-License-Identifier: Apache-2.0
# Exact finite checks for the matched-provenance research note.
from itertools import product
from collections import Counter, defaultdict
from fractions import Fraction
from math import factorial, prod
import random

rng = random.Random(20261230)

def count_sat(n, clauses):
    return sum(all(any(x[i] == s for i,s in c) for c in clauses)
               for x in product(range(2),repeat=n))

def gadgets(n,clauses):
    factors=[]; occ=[[] for _ in range(n)]; e=0
    for c in clauses:
        ports=[]; signs=[]
        for i,s in c:
            occ[i].append(e); ports.append(e); signs.append(s); e+=1
        factors.append((tuple(ports),{z for z in product(range(2),repeat=len(c))
                                     if any(a==s for a,s in zip(z,signs))}))
    def eq(ports): factors.append((tuple(ports),{(0,)*len(ports),(1,)*len(ports)}))
    for ports in occ:
        d=len(ports)
        if d==0: eq([e]);eq([e]);e+=1
        elif d<=3: eq(ports)
        else:
            # chain of d-2 equality tensors, each of arity 3
            eq([ports[0],ports[1],e]); prev=e; e+=1
            for p in ports[2:-2]:
                eq([prev,p,e]);prev=e;e+=1
            eq([prev,*ports[-2:]])
    assert Counter(j for ps,_ in factors for j in ps)==Counter({j:2 for j in range(e)})
    return e,factors

def contract(e,factors):
    return sum(all(tuple(x[j] for j in ps) in table for ps,table in factors)
               for x in product(range(2),repeat=e))

cases=[(2,[]),(1,[[(0,1)],[(0,0)]]),(1,[[(0,1)]*3]),(2,[[(0,0),(1,1)]]*4)]
for _ in range(96):
    n=rng.randrange(1,5)
    cases.append((n,[[(rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(1,4))]
                     for _ in range(rng.randrange(0,4))]))
for n,c in cases:
    e,f=gadgets(n,c); assert contract(e,f)==count_sat(n,c)
print('SAT tensor networks:',len(cases))

# Modular signed approximation. Huge exponents never require huge integers.
def residue(terms,b):
    T=b+4; mod=1<<T
    assert len(terms)<=1<<b
    a=sum(s*(1<<(T-t)) for s,t in terms if 0<t<=T)%mod
    return int(mod//4 < a < 3*mod//4)
for _ in range(1000):
    b=rng.randrange(1,8); k=rng.randrange(2); terms=[(1,1)]*k
    for i in range(((1<<b)-k)//2):
        s=rng.choice((-1,1)); t=rng.randrange(-4,3*b+9)
        terms += [(s,t),(-s,t)]
    rng.shuffle(terms)
    assert residue(terms,b)==k
    assert sum((s*Fraction(2)**(-t) for s,t in terms),Fraction())%1==Fraction(k,2)
for k in range(2):
    terms=[(1,1)]*k+[(1,10**100),(-1,10**100)]
    assert residue(terms,2)==k
# Worst-side truncation: tails with identical sign, not just cancelling pairs.
for b in range(1,12):
    for k in range(2):
        for sign in (-1,1):
            terms=[(1,1)]*k+[(sign,b+5)]*((1<<b)-k)
            assert residue(terms,b)==k
print('dyadic decoding:',1000+2+11*4)

# Check mark-and-cut: depth-2/3 fixed full binary tree, two states, two rules
# per state. Rules carry signed weight, monomial degree and leaf bit.
def trials(J):
    rules={}
    for d in range(J+1):
        for a in range(2):
            rules[d,a]=[(tuple(rng.randrange(2) for _ in range(2)) if d<J else (),
                         rng.choice((-2,-1,1,2)),rng.randrange(2),rng.randrange(2))
                        for _ in range(2)]
    leaves=list(range(1<<J,1<<(J+1))); rng.shuffle(leaves)
    h=rng.randrange(0,len(leaves)//2+1)
    pairs=list(zip(leaves[:2*h:2],leaves[1:2*h:2]))
    marked=set()
    for p,q in pairs:
        for u in (p,q):
            while u: marked.add(u); u//=2
    def expand(v,a):
        d=v.bit_length()-1
        for children,w,e,bit in rules[d,a]:
            if not children: yield w,e,{v:bit}
            else:
                for w0,e0,m0 in expand(2*v,children[0]):
                    for w1,e1,m1 in expand(2*v+1,children[1]):
                        yield w*w0*w1,e+e0+e1,m0|m1
    direct=Counter()
    for w,e,marks in expand(1,0):
        if all(marks[p]==marks[q] for p,q in pairs): direct[e]+=w
    def skeleton(todo,roots,w,e,bits):
        if not todo:
            if all(bits[p]==bits[q] for p,q in pairs): yield roots,w,e
            return
        v,a=todo[0]; rest=todo[1:]
        if v not in marked:
            yield from skeleton(rest,roots+[(v.bit_length()-1,a)],w,e,bits);return
        d=v.bit_length()-1
        for children,vw,ve,bit in rules[d,a]:
            nt=[(2*v+i,s) for i,s in enumerate(children)]
            yield from skeleton(rest+nt,roots,w*vw,e+ve,bits|({v:bit} if not children else {}))
    def hist(roots):
        rootcounts=Counter(roots)
        def go(d,carry,w,e):
            if d>J: yield w,e; return
            n=[carry[a]+rootcounts[d,a] for a in range(2)]
            for i,j in product(range(n[0]+1),range(n[1]+1)):
                nxt=[0,0]; W=w; E=e
                for a,m in enumerate((i,j)):
                    counts=(m,n[a]-m); W*=factorial(n[a])//(factorial(m)*factorial(n[a]-m))
                    for z,(children,vw,ve,_) in zip(counts,rules[d,a]):
                        W*=vw**z;E+=ve*z
                        for s in children:nxt[s]+=z
                yield from go(d+1,nxt,W,E)
        return go(0,[0,0],1,0)
    result=Counter(); sk=0
    for roots,w,e in skeleton([(1,0)],[],1,0,{}):
        sk+=1
        for w0,e0 in hist(roots):result[e+e0]+=w*w0
    assert dict((k,v) for k,v in direct.items() if v)==dict((k,v) for k,v in result.items() if v)
    return sk,len(set(direct)|set(result))
ans=[trials(2) for _ in range(25)]+[trials(3) for _ in range(8)]
print('signed mark-and-cut:',len(ans),'cases;',sum(a for a,b in ans),'valid skeletons;',sum(b for a,b in ans),'coefficient checks')
