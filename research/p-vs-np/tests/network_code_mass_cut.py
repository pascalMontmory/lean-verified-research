# SPDX-License-Identifier: Apache-2.0
# Exact independent checks: split-sheet gauge, chronological cuts, laminar sums.
from itertools import product
from fractions import Fraction as F
N=15; steps=(1,4,6)
E=[(u,u+d) for u in range(N) for d in steps if u+d<N]
W=[(u,(u+d)%N) for u in range(N) for d in steps if u+d>=N] # sink, source
ix={e:j for j,e in enumerate(W)}
assert len(E)==34 and len(W)==11 and sum(v-u for u,v in E)==112
cut=[]
for t in range(N-1):
    n=sum(u<=t<v for u,v in E)
    m=sum(v<=t<u for u,v in W)
    assert n==m;cut.append(n)
assert sum(cut)==112
print('cut sizes',cut)
# Gauge changes on sites without boundary ports.
boundary={v for e in W for v in e};inner=set(range(N))-boundary
assert inner=={6,7,8}
for bits in product((0,1),repeat=3):
    U={u for u,k in zip(sorted(inner),bits) if k}
    nc=sum((u in U)!=(v in U) for u,v in E if v-u!=1)
    nt=sum((u in U)!=(v in U) for u,v in E if v-u==1)
    assert 68-nc+nt>=58
assert nc==12 and nt==2
U=inner
# Field F4 and independent causal simulation on physical sheets.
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

def gauge(v,l,r):return int(v in U and l<r//2)
def simulate(src,r):
    # Store separate physical messages, with actual sender and receiver sheet labels.
    inbox={};out={}; payload={};vertical={}
    for (sink,v), j in ix.items():
        d=(v-sink)%N
        for s,l in product(range(2),range(r)):
            inbox[(v,d,s,l)]=src[j][s][l]
    for v in range(N):
        for s,l in product(range(2),range(r)):
            a,b,c=(inbox.pop((v,d,s,l)) for d in (1,6,4))
            for d,z in zip(steps,local(v,a,b,c)):
                u=v+d
                if u>=N:
                    j=ix[(v,u%N)];out[j,s,l]=z;continue
                target=s^gauge(v,l,r)^gauge(u,l,r)
                # tree remains straight; exchange the selected lanes at receiver before its local map
                arrival=s if d==1 else target
                key=(v,u,s,arrival)
                payload[key]=payload.get(key,0)+2
                if arrival!=target:
                    key=(u,arrival,target);vertical[key]=vertical.get(key,0)+2
                inbox[(u,d,target,l)]=z
    assert not inbox
    result=[[[out[j,s,l] for l in range(r)] for s in range(2)] for j in range(11)]
    b=2*r
    # Undirected physical vertical edge aggregates both directions.
    vwidth={v:sum(w for (u,s,t),w in vertical.items() if u==v) for v in range(N)}
    assert {v:w for v,w in vwidth.items() if w}=={6:b,9:b}
    assert sum(w*w for w in payload.values())==56*b*b
    assert sum(w*w for w in vwidth.values())==2*b*b
    # conserving sum of masses 2/d per base arc: give each nonzero channel mass proportional to width
    energy=F(0);budget=F(0)
    for u,v in E:
        d=v-u
        ws=[w for (i,j,s,t),w in payload.items() if (i,j)==(u,v)]
        assert sum(ws)==2*b
        qs=[F(w,b*d) for w in ws]
        assert sum(qs)==F(2,d)
        energy+=sum(F(w*w)/q for w,q in zip(ws,qs));budget+=sum(q*d*d for q in qs)
    assert energy==224*b*b and budget==224
    return result

cases=0
for r in (2,4,8):
    for j,s,l,k in product(range(11),range(2),range(r),range(2)):
        x=[[[0]*r for _ in range(2)] for _ in range(11)]
        x[j][s][l]=1<<k
        assert simulate(x,r)==x
        cases+=1
print('gauge basis cases',cases,'raw energy 58 b^2, weighted horizontal energy 224 b^2')
# All 2-term decompositions of crossing equality T on four binary arguments.
# For a prefix cut c, exact matrix ranks from XOR elimination, not approximate.
def rank(rows):
    piv={}
    for x in rows:
        while x:
            i=x.bit_length()-1
            if i in piv:x^=piv[i]
            else:piv[i]=x;break
    return len(piv)
T=sum(1<<x for x in range(16) if ((x&1)==((x>>2)&1) and ((x>>1)&1)==((x>>3)&1)))
# rows low c bits, cols high 4-c bits
Ds=(1,2,1)
ratios=[]
for z in range(1<<16):
    rr=[]
    for c,D in enumerate(Ds,1):
        rows=[sum(((z>>(a|(b<<c)))&1)<<b for b in range(1<<(4-c))) for a in range(1<<c)]
        rr.append(rank(rows)*(4>>D))
    ratios.append(min(rr)) # common denominator 4
assert all(ratios[z]+ratios[T^z]>=4 for z in range(1<<16))
print('all two-term F2 decompositions checked',len(ratios))
# Prefix lengths variable: from a surviving laminar term with deficits <= length,
# any connected selector support has >=1 edge crossing every proper prefix.
# Numerical constant exact: E0=224 b^2, mean deficit >= (224b-traffic)/14.
assert F(224,14)==16
print('PASS')
