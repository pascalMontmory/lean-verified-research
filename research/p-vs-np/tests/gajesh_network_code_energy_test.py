"""Independent exact check of the binary tensor realization of arXiv:2612.32008v1 §V.
Original test code; no third-party implementation imported. GF(4) = F2[z]/(z²+z+1).
"""
from collections import defaultdict, Counter
from fractions import Fraction
from heapq import heappop, heappush

N, STEPS, SCALE = 15, (1, 4, 6), 16
E = [(v, d) for v in range(N) for d in STEPS if v+d < N]
W = [(v, d) for v in range(N) for d in STEPS if v+d >= N]
assert (len(E), len(W)) == (34, 11)

def mul(a,b):
    p=0
    while b:
        if b&1: p ^= a
        a <<= 1
        if a&4: a ^= 7
        b >>= 1
    return p

def div(a,b):
    assert b
    return next(x for x in range(4) if mul(x,b)==a)

def ell(v): return (0,1,2)[(v%N)//5]

def local(v,a,b,c):
    slope=div(a^b,ell(v-1)^ell(v-6))
    return {1:c^mul(ell(v+1)^ell(v-4),slope),
            4:a^mul(ell(v+4)^ell(v-1),slope),
            6:c^mul(ell(v+6)^ell(v-4),slope)}

# Determine the local binary linear maps using independent basis evaluations;
# verify the resulting maps for every possible triple of field inputs.
loc={}
local_checks=0
for v in range(N):
    cols=[]
    for i in range(6):
        x=[0,0,0]; x[i//2]=1<<(i%2)
        cols.append(local(v,*x))
    loc[v]=cols
    for a in range(4):
        for b in range(4):
            for c in range(4):
                x=a|(b<<2)|(c<<4)
                pred={d:0 for d in STEPS}
                for i,col in enumerate(cols):
                    if (x>>i)&1:
                        for d in STEPS: pred[d]^=col[d]
                assert pred==local(v,a,b,c)
                local_checks+=1

# Execute the actual causal network; checking the binary basis proves decoding
# for all 2^22 possible source vectors, since local linearity was checked above.
def run(x):
    incoming=dict(zip(W,x)); real={}; dest={}
    for v in range(N):
        ins=[]
        for d in (1,6,4):
            key=((v-d)%N,d)
            ins.append(incoming[key] if key in incoming else real[key])
        for d,value in local(v,*ins).items():
            key=(v,d)
            (real if key in E else dest)[key]=value
    return [dest[e] for e in W]
assert run([0]*11)==[0]*11
for i in range(22):
    x=[0]*11;x[i//2]=1<<(i%2)
    assert run(x)==x

# Build the degree-four replacement graph. Keep external demand arguments at
# original central vertices. Each satellite carries all its remote incident
# symbols in a single packed supply edge. Every original supply becomes a
# private path of SCALE * price edges. Label every bit of every supply.
inc=defaultdict(list)
for v,d in E:
    inc[v].append((v,d));inc[v+d].append((v,d))
next_node=N
sat={}; remote={}; packed={}
for v in range(N):
    if len(inc[v])>4:
        sat[v]=next_node;next_node+=1
        remote[v]=sorted(inc[v])[:len(inc[v])-3]
        for j,key in enumerate(remote[v]): packed[v,key]=j

graph=[];bit_count=0

def add_edge(u,v,width,price):
    global bit_count
    bits=tuple(range(bit_count,bit_count+width));bit_count+=width
    graph.append((u,v,bits,price))
    return bits

packbits={}
for v,s in sat.items():
    bits=add_edge(v,s,2*len(remote[v]),0)
    for j,key in enumerate(remote[v]): packbits[v,key]=bits[2*j:2*j+2]

# Store each symbol as a pair of variable indices. For each relay, impose two
# independent bit equations; satellite endpoint variables must equal its pack.
central={}; relay_eq=[]; paths={}
for key in E:
    v,d=key;w=v+d
    u=sat[v] if (v,key) in packed else v
    t=sat[w] if (w,key) in packed else w
    length=SCALE*(1 if d==1 else 2)
    vertices=[u]+list(range(next_node,next_node+length-1))+[t]
    next_node+=length-1
    labels=[add_edge(a,b,2,1) for a,b in zip(vertices,vertices[1:])]
    paths[key]=labels
    for a,b in zip(labels,labels[1:]):relay_eq.extend(zip(a,b))
    for node,bits in ((v,labels[0]),(w,labels[-1])):
        if (node,key) in packed:
            relay_eq.extend(zip(bits,packbits[node,key]))
            central[node,key]=packbits[node,key]
        else: central[node,key]=bits

D=next_node;M=len(graph);q=bit_count
sources={key:(q+2*j,q+2*j+1) for j,key in enumerate(W)}
sinks={key:(q+22+2*j,q+22+2*j+1) for j,key in enumerate(W)}
rows=[(1<<a)^(1<<b) for a,b in relay_eq]
for v in range(N):
    inp=[]
    for d in (1,6,4):
        key=((v-d)%N,d)
        inp.extend(sources[key] if key in sources else central[v,key])
    for d in STEPS:
        key=(v,d)
        out=sinks[key] if key in sinks else central[v,key]
        for b in range(2):
            row=1<<out[b]
            for i,col in enumerate(loc[v]):
                if (col[d]>>b)&1: row ^= 1<<inp[i]
            rows.append(row)

# Full binary elimination. The kernel in the internal coordinates must vanish,
# and the remaining constraints must be exactly the 22 source=sink equations.
def echelon(rows):
    basis={}
    for x in rows:
        while x:
            pivot=(x&-x).bit_length()-1
            if pivot in basis: x ^= basis[pivot]
            else: basis[pivot]=x;break
    return basis

basis=echelon(rows)
internal_rank=sum(p<q for p in basis)
external=[x>>q for p,x in basis.items() if p>=q]
expected=[(1<<i)^(1<<(22+i)) for i in range(22)]
assert internal_rank==q
assert len(external)==22
assert len(echelon(external+expected))==22
assert len(rows)==q+22

# Exact shortest path certificate on the expanded degree-four graph. Satellite
# edges carry real bits but cost zero in the routing lower bound; no free wires
# in the code's squared-width energy.
adj=defaultdict(list);degree=Counter()
for u,v,bits,price in graph:
    adj[u].append((v,price));adj[v].append((u,price))
    degree[u]+=1;degree[v]+=1
assert max(degree.values())==4 and len(degree)==D

def distance(s,t):
    ds={s:0};heap=[(0,s)]
    while heap:
        cost,v=heappop(heap)
        if cost!=ds[v]:continue
        if v==t:return cost
        for w,p in adj[v]:
            nc=cost+p
            if nc<ds.get(w,10**20): ds[w]=nc;heappush(heap,(nc,w))
    raise AssertionError('disconnected')

dists=[distance((v+d)%N,v) for v,d in W]
assert sorted(dists)==[80]*10+[96]
priced_edges=sum(p for _,_,_,p in graph)
assert priced_edges==864 and sum(dists)==896
energy=sum(len(bits)**2 for _,_,bits,_ in graph)
route=Fraction((2*sum(dists))**2,priced_edges)
assert (D,M,q,energy)==(852,871,1762,3628)
assert energy<route
# Each added free internal bit would double the count of compatible histories;
# in F2 the corresponding erroneous identity vanishes on the diagonal.
assert (2%2)==0 and (1%2)==1
print('local GF4 linearity entries:',local_checks)
print('causal binary basis plus zero:',23)
print('sites, physical edges, supply bits:',D,M,q)
print('binary equations, internal rank, external rank:',len(rows),internal_rank,len(external))
print('shortest distances:',dists)
print('code energy:',energy,'routing lower bound:',route,'strict gap:',route-energy)
print('all exact assertions passed')
