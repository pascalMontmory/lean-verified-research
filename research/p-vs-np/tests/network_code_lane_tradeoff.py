# SPDX-License-Identifier: Apache-2.0
# Exact independent-lane covering certificate, not a Lean proof.
from itertools import combinations, product
from collections import Counter
from pathlib import Path
src=Path(__file__).with_name('network_code_signed_lifts.py').read_text()
exec(src.split('A=np.array')[0])

def kernel_words(R):
    b={}
    for z in R:
        while z:
            p=z.bit_length()-1
            if p in b: z^=b[p]
            else: b[p]=z; break
    K=[0]
    for j in range(20):
        if j in b: continue
        z=1<<j
        for k in sorted(b):
            if (b[k]&z).bit_count()%2: z^=1<<k
        assert all(not ((z&r).bit_count()%2) for r in R)
        K += [w^z for w in K]
    assert len(K)==2**(20-len(b))
    return frozenset(K)-{0}

candidates=[]
for k in (1,2,3):
    for inds in combinations(range(11),k):
        for vals in product(range(1,4),repeat=k-1):
            a=np.zeros(11,dtype=np.uint8); a[list(inds)]=(1,*vals)
            R=rows(a,True); K=kernel_words(R)
            assert K
            candidates.append((len(K),tuple(int(x) for x in a),K))
used=set(); chosen=[]
for size,a,K in sorted(candidates):
    if used.isdisjoint(K):
        chosen.append((a,K));used.update(K)
assert len(used)==sum(len(K) for a,K in chosen)
print('candidates',len(candidates),'packing',len(chosen),'sizes',dict(Counter(len(K) for a,K in chosen)),'union',len(used))
# Independent check: every pair of chosen kernels has trivial intersection,
# via elimination on their combined equations (without enumerating kernels).
for (a,K),(b,L) in combinations(chosen,2):
    assert rank(rows(np.array(a),True)+rows(np.array(b),True))==20
# Direct simulation of all tensions for every chosen witness.
inputs=np.array([a for a,K in chosen],dtype=np.uint8).T
expected={x:i for i,(a,K) in enumerate(chosen) for x in K}
for lo in range(0,1<<20,8192):
    xs=np.arange(lo,lo+8192,dtype=np.uint32);live={};out={}
    for j,e in enumerate(W):
        q=np.zeros((len(xs),len(chosen),2),dtype=np.uint8);q[:,:,0]=inputs[j];live[e]=q
    for v in range(N):
        ins=[live.pop(((v-d)%N,d)) for d in (1,6,4)]
        for d,p in zip(STEPS,local(v,*ins)):
            e=(v,d)
            if e in CH:
                m=((xs>>CH[e])&1)!=0;p[m]=p[m,:,::-1]
            (live if e in E else out)[e]=p
    p=np.stack([out[e] for e in W],axis=1)
    same=(p[:,:,:,0]==inputs[None,:,:]) & (p[:,:,:,1]==0)
    swapped=(p[:,:,:,1]==inputs[None,:,:]) & (p[:,:,:,0]==0)
    ok=(same|swapped).all(axis=1)
    for j,x in enumerate(xs):
        actual=np.flatnonzero(ok[j])
        if x==0: assert len(actual)==len(chosen)
        elif int(x) in expected: assert actual.tolist()==[expected[int(x)]]
        else: assert len(actual)==0
for a,K in chosen: print('witness', ''.join(map(str,a)), 'nonzero tensions',len(K))
print('pairwise elimination checks',len(chosen)*(len(chosen)-1)//2,'direct simulations',(1<<20)*len(chosen))
print('all assertions passed')
