# SPDX-License-Identifier: Apache-2.0
# Exact certificates for fixed-map C2 lifts of the Zhang--Li--Li code.
# 2027-01-01. Python 3 + NumPy. No randomness, no floating point.
from itertools import combinations, product
import numpy as np

N=15; STEPS=(1,4,6)
E=[(v,d) for v in range(N) for d in STEPS if v+d<N]
W=[(v,d) for v in range(N) for d in STEPS if v+d>=N]
C=[e for e in E if e[1]!=1]; CH={e:i for i,e in enumerate(C)}
assert (len(E),len(W),len(C))==(34,11,20)

def mul(a,b):
    p=0
    while b:
        if b&1: p^=a
        a<<=1
        if a&4: a^=7
        b>>=1
    return p
M=np.array([[mul(a,b) for b in range(4)] for a in range(4)],dtype=np.uint8)
I=[0,1,3,2]
def ell(v): return (0,1,2)[(v%15)//5]
def local(v,a,b,c):
    s=M[a^b,I[ell(v-1)^ell(v-6)]]
    return (c^M[ell(v+1)^ell(v-4),s],
            a^M[ell(v+4)^ell(v-1),s],
            c^M[ell(v+6)^ell(v-4),s])

def derivative(twist):
    U=np.eye(11,dtype=np.uint8); Z=np.zeros(11,dtype=np.uint8)
    live={e:(U[j].copy(),Z.copy()) for j,e in enumerate(W)}; out={}
    for v in range(N):
        x,y=zip(*(live.pop(((v-d)%N,d)) for d in (1,6,4)))
        for d,p,q in zip(STEPS,local(v,*x),local(v,*y)):
            e=(v,d); (live if e in E else out)[e]=(p,q^p if e==twist else q)
    assert not live
    return tuple(np.stack([out[e][i] for e in W]) for i in (0,1))
U,Z=derivative(None); assert np.array_equal(U,np.eye(11)) and not Z.any()
D=np.stack([derivative(e)[1] for e in C])
def response(a): return np.bitwise_xor.reduce(M[D,a[None,None,:]],axis=2)
def rows(a,swaps):
    V=response(a); R=[]
    for i,t in enumerate(a):
        if not swaps or t==0:
            R.extend([[int(v>>b)&1 for v in V[:,i]] for b in (0,1)])
        else: R.append([int(v not in (0,t)) for v in V[:,i]])
    return [sum(int(v)<<j for j,v in enumerate(r)) for r in R]
def rank(R):
    basis={}
    for x in R:
        while x:
            p=x.bit_length()-1
            if p in basis: x^=basis[p]
            else: basis[p]=x;break
    return len(basis)
A=np.array([1,0,0,0,0,0,0,0,3,0,0],dtype=np.uint8)
B=np.array([1,0,0,0,0,0,0,1,0,0,0],dtype=np.uint8)
F=np.array([1,3,3,3,3,3,3,1,0,0,3],dtype=np.uint8)
assert (rank(rows(A,True)),rank(rows(B,True)),rank(rows(A,True)+rows(B,True)),rank(rows(F,False)))==(18,15,20,20)
print('response constraints: A=18, B=15, joint=20, fixed-endpoint F=20')
# A one-lane point witness with arbitrary endpoint swaps is impossible:
# support >=3 gives at most 22-3 equations; check every smaller support.
rmax=0; count=0
for k in range(3):
    for inds in combinations(range(11),k):
        for vals in product(range(1,4),repeat=k):
            a=np.zeros(11,dtype=np.uint8); a[list(inds)]=vals
            rmax=max(rmax,rank(rows(a,True))); count+=1
assert (count,rmax)==(529,18)
print('small supports:',count,'maximum independent constraints:',rmax)
# Independent check: directly run two-sheet causal code, NOT the dual-number
# derivative or elimination. All 2^20 twists, three parallel test inputs.
inputs=np.stack([A,B,F],axis=1) # demands x lanes
hits=np.zeros(4,dtype=np.int64)
for lo in range(0,1<<20,1<<15):
    xs=np.arange(lo,min(lo+(1<<15),1<<20),dtype=np.uint32)
    live={}; out={}
    for j,e in enumerate(W):
        q=np.zeros((len(xs),3,2),dtype=np.uint8);q[:,:,0]=inputs[j];live[e]=q
    for v in range(N):
        ins=[live.pop(((v-d)%N,d)) for d in (1,6,4)]
        for d,p in zip(STEPS,local(v,*ins)):
            e=(v,d)
            if e in CH:
                m=((xs>>CH[e])&1)!=0
                p[m]=p[m,:,::-1]
            (live if e in E else out)[e]=p
    assert not live
    p=np.stack([out[e] for e in W],axis=1)
    same=(p[:,:,:,0]==inputs[None,:,:]) & (p[:,:,:,1]==0)
    swapped=(p[:,:,:,1]==inputs[None,:,:]) & (p[:,:,:,0]==0)
    ok=(same|swapped).all(axis=1)
    joint=ok[:,0]&ok[:,1]
    fixed=same[:,:,2].all(axis=1)
    hits+=np.array([ok[:,0].sum(),ok[:,1].sum(),joint.sum(),fixed.sum()])
    assert np.array_equal(xs[joint],np.array([0],dtype=np.uint32) if lo==0 else np.array([],dtype=np.uint32))
    assert np.array_equal(xs[fixed],xs[joint])
assert hits.tolist()==[4,32,1,1]
print('direct two-sheet exhaustive hits A,B,A&B,F fixed:',hits.tolist(),'of',1<<20)
print('all assertions passed')
