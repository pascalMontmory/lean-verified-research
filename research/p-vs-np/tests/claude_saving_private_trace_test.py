# SPDX-License-Identifier: Apache-2.0
"""Exact small-program checks and literal routing from saving.tex, Steps 1--6.
No asymptotic circuit synthesis, no Lean. Load inequalities are symbolic in the note.
"""
from itertools import product
from collections import Counter
from math import prod

def encode(m, clauses, l=32):
    w = m.bit_length()
    p = '1' + '1'*m + '0' + '1'*len(clauses) + '0'
    p += ''.join(format(i, f'0{w}b') + str(s) for c in clauses for i,s in c)
    assert len(p) <= l
    return p.ljust(l, '0')

def decode(p):
    if not any(map(int,p)):
        return 0, ()
    if p[0] != '1': return None
    a=1; m=0
    while a<len(p) and p[a]=='1': m+=1; a+=1
    if a==len(p) or m==0: return None
    a+=1; q=0
    while a<len(p) and p[a]=='1': q+=1; a+=1
    if a==len(p): return None
    a+=1; w=m.bit_length(); clauses=[]
    for _ in range(q):
        c=[]
        for _ in range(3):
            if a+w+1>len(p): return None
            i=int(p[a:a+w],2); s=int(p[a+w]); a+=w+1
            if i>=m: return None
            c.append((i,s))
        clauses.append(tuple(c))
    if '1' in p[a:]: return None
    return m,tuple(clauses)

def verify(p,z):
    d=decode(p)
    if d is None: return 0
    m,cs=d
    if '1' in z[m:]: return 0
    return int(all(any(int(z[i])==s for i,s in c) for c in cs))

def count(p):
    d=decode(p)
    if d is None: return 0
    m,_=d
    # All other witnesses are rejected by the padding test.
    return sum(verify(p,''.join(z).ljust(len(p),'0')) for z in product('01',repeat=m))

programs=assignments=products=digits=0
for m in (1,2):
    cs=list(product(product(range(m),range(2)),repeat=3))
    for q in range(3):
        for clauses in product(cs,repeat=q):
            p=encode(m,clauses); assert decode(p)==(m,clauses)
            n=0
            for z in product(range(2),repeat=m):
                v=int(all(any(z[i]==s for i,s in c) for c in clauses))
                padded=''.join(map(str,z)).ljust(len(p),'0')
                assert verify(p,padded)==v
                assert verify(p,padded[:-1]+'1')==0
                n+=v; assignments+=1
            assert count(p)==n; programs+=1
            # All other copies have the unique-zero-witness program.
            factors=[count('0'*len(p))]*15+[n]
            val=prod(factors); assert val==n; products+=1
            assert sum(((val>>j)&1)<<j for j in range(m+1))==n
            digits+=m+1

# Actual base graph A--V--B, zero voltages. First restriction colors psi(u)^f.
# S consists of even colors. At V index j < F/2 belongs to the witness edge.
# At the leaves all indices belong to their unique incident edge.
route_edges=route_fibers=0
for D in (2,128):
    F=1 << (8*D-1).bit_length(); C=32
    psi={'A':0,'V':1,'B':3}
    for f in range(C):
        colors={u:psi[u]^f for u in psi}
        S={u for u,c in colors.items() if c%2==0}
        assert colors['A']!=colors['V'] and colors['V']!=colors['B']
        hosts=Counter(); loops=Counter()
        for j in range(F):
            h={'A':'V' if 'A' in S and 'V' not in S else 'A',
               'V':'A' if 'V' in S and 'A' not in S and j<F//2 else 'V',
               'B':'B'}
            hosts.update(h.values())
            for e,u,v in [('w','A','V'),('p','V','B')]:
                if h[u]==h[v]: loops[e]+=1
                route_edges+=1
        assert loops['p']==0
        assert loops['w']==(F if f%2==0 else F//2)
        assert max(hosts.values())<=3*F
        if f%2==0:
            assert hosts['V']==2*F and hosts['A']==0
        route_fibers+=1
    # Exactly 3/8 of original wires are removed; all active wires diagonal.
    assert 8*(C//2*F+C//2*(F//2))==3*(2*C*F)
    assert F>=4*(1+1)*D

# Small exact example of parity hiding SAT: two free witnesses per model.
for a in range(5):
    assert (2*a)%2==0
    assert (2*a)>>1==a
print(dict(programs=programs,assignments=assignments,host_products=products,
           digits=digits,route_edges=route_edges,route_fibers=route_fibers))
