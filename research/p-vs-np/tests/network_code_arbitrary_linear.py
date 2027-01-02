# SPDX-License-Identifier: Apache-2.0
# Exact path certificate for arbitrary binary-linear two-sheet edge maps.
# Python 3; no dependencies, random numbers or floating point.
from itertools import product
N=15; STEPS=(1,4,6)
E=[(v,d) for v in range(N) for d in STEPS if v+d<N]
W=[(v,d) for v in range(N) for d in STEPS if v+d>=N]
C=[e for e in E if e[1]!=1]; CH={e:i for i,e in enumerate(C)}
assert (len(E),len(W),len(C))==(34,11,20)
def mul(a,b):
    p=0
    while b:
        if b&1:p^=a
        a<<=1
        if a&4:a^=7
        b>>=1
    return p
def ell(v):return (0,1,2)[(v%15)//5]
def local(v,a,b,c):
    s=mul(a^b,[0,1,3,2][ell(v-1)^ell(v-6)])
    return (c^mul(ell(v+1)^ell(v-4),s),a^mul(ell(v+4)^ell(v-1),s),c^mul(ell(v+6)^ell(v-4),s))
A=[list(zip(*(local(v,*(int(k==j) for k in range(3))) for j in range(3)))) for v in range(N)]
# Build actual directed paths, with scalar products between unknown edge maps.
live={e:[[(1,)] if i==j else [] for i in range(11)] for j,e in enumerate(W)}; out={}
for v in range(N):
    x=[live.pop(((v-d)%N,d)) for d in (1,6,4)]
    for j,d in enumerate(STEPS):
        e=(v,d); z=[[] for _ in W]
        for l in range(11):
            for k in range(3):
                c=A[v][j][k]
                if c:
                    for p in x[k][l]:
                        q=p[:-1]+(mul(p[-1],c),)
                        if e in CH:q=q+(CH[e],1)
                        z[l].append(q)
        (live if e in E else out)[e]=z
assert not live
H=[out[e] for e in W]
def reduced(paths,known):
    # Identity substitution, then expand scalar multiplications in F2-basis {1,w}.
    s=set()
    for p in paths:
        q=[p[0]]
        for e,c in zip(p[1::2],p[2::2]):
            if e in known:q[-1]=mul(q[-1],c)
            else:q.extend([e,c])
        for sc in product(*[[1<<k for k in range(2) if c&(1<<k)] for c in q[::2]]):
            t=list(q);t[::2]=sc;t=tuple(t)
            if t in s:s.remove(t)
            else:s.add(t)
    return s
order=[(10,0,10),(8,0,7),(12,1,10),(7,0,9),(11,2,10),(6,0,5),(9,1,7),(14,3,10),(5,0,6),(13,4,10),(4,0,3),(16,5,10),(3,0,4),(15,6,10),(2,0,1),(18,7,10),(1,0,2),(17,9,10),(0,0,8),(19,8,10)]
known=set(); bounds={}
for e,i,j in order:
    assert i!=j and e not in known
    paths=H[i][j]; q=reduced(paths,known)
    candidates=[]
    for a,b in product(range(1,4),repeat=2):
        # q = multiplication b composed with (S_e - I) composed with multiplication a
        expected=reduced([(a,e,b),(mul(a,b),)],set())
        if q==expected:candidates.append((a,b))
    assert len(candidates)==1,(e,q,candidates)
    counts={k:sum(p[1::2].count(k) for p in paths) for k in known}
    bounds[e]=1+sum(counts[k]*bounds[k] for k in known)
    print(e,i,j,candidates[0],bounds[e]);known.add(e)
assert len(known)==20 and sum(bounds.values())==2053
for i,j in product(range(11),repeat=2):assert reduced(H[i][j],known)==({(1,)} if i==j else set())
# Independent direct causal propagation on full binary basis for arbitrary maps.
def sc(a,x,n):return sum(mul(a,(x>>k)&3)<<k for k in range(0,n,2))
def app(S,x):
    y=0
    for k,c in enumerate(S):
        if x>>k&1:y^=c
    return y
def rank(cols):
    piv={}
    for x in cols:
        while x:
            k=x.bit_length()-1
            if k in piv:x^=piv[k]
            else:piv[k]=x;break
    return len(piv)
def direct(S,n,source,x):
    live={e:x if j==source else 0 for j,e in enumerate(W)};out={}
    for v in range(N):
        ins=[live.pop(((v-d)%N,d)) for d in (1,6,4)]
        for j,d in enumerate(STEPS):
            z=sc(A[v][j][0],ins[0],n)^sc(A[v][j][1],ins[1],n)^sc(A[v][j][2],ins[2],n)
            e=(v,d)
            if e in CH:z=app(S[CH[e]],z)
            (live if e in E else out)[e]=z
    return [out[e] for e in W]
def check(S,n):
    B=[[[] for _ in W] for _ in W]
    for j in range(11):
        for k in range(n):
            x=1<<k; y=direct(S,n,j,x)
            for i in range(11):
                B[i][j].append(y[i]); z=0
                for p in H[i][j]:
                    t=sc(p[0],x,n)
                    for e,c in zip(p[1::2],p[2::2]):t=sc(c,app(S[e],t),n)
                    z^=t
                assert y[i]==z
    R=max(rank(B[i][j]) for i,j in product(range(11),repeat=2) if i!=j)
    k=[rank([x^(1<<i) for i,x in enumerate(s)]) for s in S]
    assert all(k[e]<=bounds[e]*R for e in range(20))
    assert sum(k)<=2053*R
    # n=4r, b=2r: straight/cross block rank cost in original sheet coordinates.
    b=n//2;mask=(1<<b)-1; energy=14*2*b*b
    for s in S:
        energy+=sum(rank([(x>>off)&mask for x in s[start:start+b]])**2 for off,start in product((0,b),repeat=2))
    assert 68*b*b-energy<=4*b*sum(k)
    return R
# Every elementary perturbation on each chord, all rank-one perturbations on chord 10.
# Additional dense configurations, including singular matrices, for 1, 2 and 3 lanes.
cases=0; basis_vectors=0
for n in (4,8,12):
    I=tuple(1<<j for j in range(n)); Z=(0,)*n; cases_here=0
    if n==4:
        for e in range(20):
            for u in (range(1,1<<n) if e==10 else I):
                for v in (range(1,1<<n) if e==10 else I):
                    S=[I]*20;S[e]=tuple(x^(u if v>>j&1 else 0) for j,x in enumerate(I));check(S,n);cases_here+=1
    for t in range(12):
        S=[tuple(((1<<((j+e+t)%n))^(1<<((2*j+e+1)%n))) if (e+t)%3 else Z[j] for j in range(n)) for e in range(20)]
        check(S,n);cases_here+=1
    cases+=cases_here;basis_vectors+=cases_here*11*n
print('cases',cases,'basis vectors',basis_vectors,'sum of bounds',sum(bounds.values()),'PASS')
