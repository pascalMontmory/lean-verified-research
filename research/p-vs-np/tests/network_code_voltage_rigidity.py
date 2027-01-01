# SPDX-License-Identifier: Apache-2.0
# Exact independent calculation for Zhang--Li--Li arXiv:2612.32008v1, Sec. V.
# Python 3 + NumPy; field elements 0,1,w,w+1, w^2=w+1.
import numpy as np

N=15; STEPS=(1,4,6)
E=[(v,d) for v in range(N) for d in STEPS if v+d<N]
W=[(v,d) for v in range(N) for d in STEPS if v+d>=N]
C=[e for e in E if e[1]!=1]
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
I=np.array([0,1,3,2],dtype=np.uint8)
def ell(v): return (0,1,2)[(v%15)//5]
def local(v,a,b,c):
    s=mul(a^b,int(I[ell(v-1)^ell(v-6)]))
    return [c^mul(ell(v+1)^ell(v-4),s),
            a^mul(ell(v+4)^ell(v-1),s),
            c^mul(ell(v+6)^ell(v-4),s)]
A=[np.array([local(v,*[int(j==i) for j in range(3)]) for i in range(3)],dtype=np.uint8).T for v in range(N)]
def mm(a,b): return np.bitwise_xor.reduce(M[a[:,:,None],b[None,:,:]],axis=1)
def inv3(a):
    b=np.concatenate((a,np.eye(3,dtype=np.uint8)),axis=1)
    for i in range(3):
        p=next(j for j in range(i,3) if b[j,i]); b[[i,p]]=b[[p,i]]
        b[i]=M[I[b[i,i]],b[i]]
        for j in range(3):
            if j!=i: b[j]^=M[b[j,i],b[i]]
    return b[:,3:]
B=[inv3(a) for a in A]
assert all(np.array_equal(mm(a,b),np.eye(3)) for a,b in zip(A,B))
# First-order propagation: ring F4[epsilon]/epsilon^2.
# For a double cover, t=1+epsilon. Gauge all step-1 edges to identity.
def transfer2(twist):
    src={e:(np.eye(11,dtype=np.uint8)[j],np.zeros(11,dtype=np.uint8)) for j,e in enumerate(W)}
    live=dict(src); dst={}
    for v in range(N):
        x,y=map(np.stack,zip(*(live.pop(((v-d)%N,d)) for d in (1,6,4))))
        x=mm(A[v],x); y=mm(A[v],y)
        for j,d in enumerate(STEPS):
            e=(v,d); z=y[j].copy()
            if e==twist: z^=x[j]
            (live if e in E else dst)[e]=(x[j],z)
    assert not live
    return tuple(np.stack([dst[e][i] for e in W]) for i in (0,1))
U,V=transfer2(None)
assert np.array_equal(U,np.eye(11)) and not V.any()
cols=[]
for e in C:
    u,v=transfer2(e); assert np.array_equal(u,U)
    # Off-diagonal epsilon coefficient must vanish; diagonal must be 0 or 1.
    cols.append([int(v[i,j]>>b)&1 for i in range(11) for j in range(11) for b in (0,1) if i!=j or b==1])
rows=[sum(int(x)<<i for i,x in enumerate(r)) for r in zip(*cols)]
basis={}
for x in rows:
    while x:
        p=x.bit_length()-1
        if p in basis: x^=basis[p]
        else: basis[p]=x; break
assert len(basis)==20
print('C2: constraints, independent pivots, gauge-fixed assignments covered:',len(rows),len(basis),2**20)
# Triple cover: necessary specialization of F4[C3] at t=w.
# Each chord scalar is 1,w,w+1. Forward A and backward B^{-1} at the cut
# must agree up to nonzero COLUMN scalings if the complete transfer is diagonal.
def half(reverse=False):
    keys=list(W); X=np.eye(11,dtype=np.uint8)[None,:,:]; volt=[]
    for v in (range(14,4,-1) if reverse else range(5)):
        ins=[((v-d)%N,d) for d in (1,6,4)]; outs=[(v,d) for d in STEPS]
        old,new,Q=(outs,ins,B[v]) if reverse else (ins,outs,A[v])
        inds=[keys.index(k) for k in old]
        def branch(X,e):
            j=keys.index(e); n=len(X); X=np.repeat(X,3,axis=0)
            X[:,j,:]=M[np.tile(np.array([1,2,3],dtype=np.uint8),n)[:,None],X[:,j,:]]
            volt.append(e); return X
        if reverse:
            for e in outs:
                if e in C: X=branch(X,e) # enumerate inverse scalars
        X[:,inds,:]=np.bitwise_xor.reduce(M[Q[None,:,:,None],X[:,None,inds,:]],axis=2)
        for j,k in zip(inds,new): keys[j]=k
        if not reverse:
            for e in outs:
                if e in C: X=branch(X,e)
    order=sorted(range(11),key=lambda j:keys[j]); X=X[:,order,:]
    piv=np.argmax(X!=0,axis=1); val=np.take_along_axis(X,piv[:,None,:],axis=1)
    assert np.all(val!=0)
    return M[I[val],X],[keys[j] for j in order],volt
P,pk,pv=half(); Q,qk,qv=half(True)
assert pk==qk and len(pv)==len(qv)==10 and set(pv+qv)==set(C)
assert len(P)==len(Q)==3**10
index={}
for i,r in enumerate(P): index.setdefault(r.tobytes(),[]).append(i)
matches=[(i,j) for j,r in enumerate(Q) for i in index.get(r.tobytes(),[])]
assert matches==[(0,0)]
print('C3: forward states, backward states, matching pairs, assignments covered:',len(P),len(Q),len(matches),3**20)
print('all exact assertions passed')
