#!/usr/bin/env python3
"""Exact finite combinatorial checks, not a proof of tensor identities."""
from collections import Counter, defaultdict
from fractions import Fraction as F
import random, math
rng=random.Random(310127)
# Epsilon deliberately large for miniature tests; rational asymptotic check below.
eps=F(1,2)
u,d,V,J=16,4,5,8
K=u*d
# regular directed multigraph: one arc per slot and per destination slot.
arcs=[(x,(x+h+1)%V,h,rng.randrange(u),rng.randrange(d),rng.randrange(J)) for x in range(V) for h in range(d)]
# balanced signs paired; choose greedily satisfying every prior incidence
f={}
for x in range(V):
    for _ in range(100000):
        a=[rng.choice((-1,1)) for _ in range(u//2)]
        z=tuple(a+[-i for i in a])
        if all(abs(sum(z[i]*f[y][i^shift] for i in range(u)))<=eps*u for s,t,h,shift,sh,tg in arcs for y in ([t] if s==x and t in f else [s] if t==x and s in f else [])):
            f[x]=z;break
    else: raise AssertionError('no balanced sign found')
# tag offsets satisfying source constraints (J=8 too small for general exclusion;
# layout role counting is independent of offsets, so choose arbitrary here).
phi=[rng.randrange(J) for _ in range(V)]
# one arc for every actual position, XOR shifts on lane and slots
outarc={(x,h):(y,shU,shH,shJ) for x,y,h,shU,shH,shJ in arcs}
def host(v,layout):
    x,i,h,j=v
    if f[x][i]==1:return (x,j)
    jj=j^phi[x]
    if layout==1:return (x,jj)
    y,_,_,sj=outarc[x,h];return (y,jj^sj)
positions=[(x,i,h,j) for x in range(V) for i in range(u) for h in range(d) for j in range(J)]
checks=0
for layout in [1,2]:
    counts=Counter(host(v,layout) for v in positions)
    assert set(counts.values())=={K};checks+=len(counts)
    tt=Counter(); cd=defaultdict(list)
    for x,y,h,su,sh,sj in arcs:
        c=Counter((f[x][i],f[y][i^su]) for i in range(u))
        assert all((1-eps)*u/4<=c[a,b]<=(1+eps)*u/4 for a in [-1,1] for b in [-1,1]);checks+=4
        for j in range(J):
            for i in range(u):
                for slot in range(d):
                    s=(x,i,slot,j); t=(y,i^su,slot^sh,j^sj)
                    if f[x][i]==f[y][i^su]==1:tt[x,h,j]+=1
                    else:
                        C,D=(s,t) if f[x][i]==-1 else (t,s)
                        cx,ci,ch,cj=C
                        cd[cx,ch,cj^phi[cx]].append(D)
    roles=[Counter(),Counter(),Counter()]
    for x,y,h,su,sh,sj in arcs:
        for j in range(J):
            key=x,h,j; q=len(cd[key]); t=tt[key]
            assert (3-eps)*K/4<=q<=(3+eps)*K/4
            assert (1-eps)*K/4<=t<=(1+eps)*K/4
            assert F(3*t,q)<=(1+eps)/(1-eps/3);checks+=3
            roles[0][x,j]+=q;roles[1][y,j^sj]+=q
            for D in cd[key]:roles[2][host(D,layout)]+=1
    for c in roles:
        assert all(v<=d*(1+eps)*3*K/4 for v in c.values());checks+=len(c)
        assert all(c[x,j]==c[x,0] for x in range(V) for j in range(J));checks+=V*J
# Check exact asymptotic rational parameters, independent of miniature epsilon.
e,z,H=F(1,1000),F(1,1024),F(951,500)
rho=H*(1+e)**2/(2*(1-z)*(1-e/3))
assert rho==F(1386040656,1452640625) and 2*rho**16<1
# Exact rounding test for variable counts and AB loads, random integer widths.
for _ in range(2000):
    nt=rng.randrange(8,25); q=rng.randrange(40,57)
    if F(3*nt,q)>(1+eps)/(1-eps/3):continue
    b=[rng.randrange(100) for _ in range(nt)]; W=sum(b); a,r=divmod(W,q)
    E=3*((q-r)*a*a+r*(a+1)**2)
    assert E<=((1+eps)/(1-eps/3))*sum(v*v for v in b)+F(3*q,4)
    checks+=1
# Stub matching for tag-independent deficits: pair stubs of tag j to tag j xor 1.
for _ in range(100):
    a=[rng.randrange(20) for _ in range(V)]; b=a[:];rng.shuffle(b)
    src=[x for x in range(V) for _ in range(a[x])]; dst=[x for x in range(V) for _ in range(b[x])]
    pairs=[((x,j),(y,j^1)) for j in range(J) for x,y in zip(src,dst)]
    assert all(x!=y for x,y in pairs)
    assert Counter(x for x,y in pairs)==Counter({(x,j):a[x] for x in range(V) for j in range(J) if a[x]})
    assert Counter(y for x,y in pairs)==Counter({(x,j):b[x] for x in range(V) for j in range(J) if b[x]});checks+=1
print('checks',checks,'rho',rho,'2*rho^16 < 1:',2*rho**16<1)
