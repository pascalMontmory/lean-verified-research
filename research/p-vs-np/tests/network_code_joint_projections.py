# SPDX-License-Identifier: Apache-2.0
# Exact verification of joint binary-linear projection twists on the 15-site code.
# No random or floating-point arithmetic. Python 3, NumPy.
import numpy as np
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
M=np.array([[mul(a,b) for b in range(4)] for a in range(4)],dtype=np.uint8)
INV=[0,1,3,2]
def ell(v):return (0,1,2)[(v%15)//5]
def local(v,a,b,c):
    s=M[a^b,INV[ell(v-1)^ell(v-6)]]
    return (c^M[ell(v+1)^ell(v-4),s],a^M[ell(v+4)^ell(v-1),s],c^M[ell(v+6)^ell(v-4),s])
def derivative(twist,frob=False):
    U=np.eye(11,dtype=np.uint8);Z=np.zeros(11,dtype=np.uint8)
    live={e:(U[j].copy(),Z.copy()) for j,e in enumerate(W)};out={}
    for v in range(N):
        x,y=zip(*(live.pop(((v-d)%N,d)) for d in (1,6,4)))
        for d,p,q in zip(STEPS,local(v,*x),local(v,*y)):
            e=(v,d);(live if e in E else out)[e]=(p,q^(M[p,p] if frob else p) if e==twist else q)
    assert not live
    return tuple(np.stack([out[e][i] for e in W]) for i in (0,1))
U,Z=derivative(None);assert np.array_equal(U,np.eye(11)) and not Z.any()
Ds=[np.stack([derivative(e,f)[1] for e in C]) for f in (False,True)]
mask=~np.eye(11,dtype=bool)
# Row reduction with a tracked left inverse: J_f A_f = I_20.
def left_inverse(A):
    A=A.copy();R=np.eye(len(A),dtype=np.uint8);k=0
    for j in range(A.shape[1]):
        p=next((i for i in range(k,len(A)) if A[i,j]),None)
        assert p is not None
        A[[k,p]]=A[[p,k]];R[[k,p]]=R[[p,k]]
        z=INV[A[k,j]];A[k]=M[A[k],z];R[k]=M[R[k],z]
        for i in range(len(A)):
            if i!=k and A[i,j]:
                z=A[i,j];A[i]^=M[A[k],z];R[i]^=M[R[k],z]
        k+=1
    J=R[:k];return J
As=[D[:,mask].T.copy() for D in Ds];Js=[left_inverse(A) for A in As]
for A,J in zip(As,Js):
    assert np.array_equal(np.bitwise_xor.reduce(M[J[:,:,None],A[None,:,:]],axis=1),np.eye(20,dtype=np.uint8))
weights=np.count_nonzero(Js[0],axis=1)+np.count_nonzero(Js[1],axis=1)
B=int(2*max(weights));print('GF4 ranks: 20,20; inverse row weight sums:',weights.tolist(),'B=',B)
# Direct independent propagation of both sheets on all basis vectors, with arbitrary
# F2-linear projections, even noncommuting. Matrix rows encode output bit coordinates.
def rank2(A):
    A=A.copy();k=0
    for j in range(A.shape[1]):
        p=next((i for i in range(k,len(A)) if A[i,j]),None)
        if p is None:continue
        A[[k,p]]=A[[p,k]]
        for i in range(k+1,len(A)):
            if A[i,j]:A[i]^=A[k]
        k+=1
    return k
def apply(P,a):
    # a: (...,r) GF4 symbols. P: (2r,2r) binary matrix, acting on column bits.
    bits=np.stack((a&1,a>>1),axis=-1).reshape(*a.shape[:-1],-1)
    b=(bits@P.T)%2;b=b.reshape(*a.shape,2)
    return b[...,0]|(b[...,1]<<1)
def parts(P,r):
    # P = P_linear + P_semilinear. Evaluate both on a GF4 basis.
    u=np.eye(r,dtype=np.uint8);v=apply(P,u);w=apply(P,M[2,u]);
    return w^M[3,v],w^M[2,v]
def direct(Ps,r):
    # Full augmentation basis over F2; initial first sheet a, second sheet zero.
    n=22*r;a=np.zeros((n,11,r),dtype=np.uint8)
    for t in range(n):a[t,t//(2*r),(t//2)%r]=1<<(t%2)
    live={e:(a[:,j,:].copy(),np.zeros((n,r),dtype=np.uint8)) for j,e in enumerate(W)};out={}
    for v in range(N):
        x,y=zip(*(live.pop(((v-d)%N,d)) for d in (1,6,4)))
        for d,p,q in zip(STEPS,local(v,*x),local(v,*y)):
            e=(v,d)
            if e in CH:
                z=apply(Ps[CH[e]],p^q);p=p^z;q=q^z
            (live if e in E else out)[e]=(p,q)
    assert not live
    p=np.stack([out[e][0] for e in W],axis=1);q=np.stack([out[e][1] for e in W],axis=1)
    assert np.array_equal(p^q,a)
    predicted=np.zeros_like(q)
    for e,P in enumerate(Ps):
        A,B=parts(P,r)
        for D,T,inp in [(Ds[0][e],A,a),(Ds[1][e],B,M[a,a])]:
            v=np.bitwise_xor.reduce(M[inp[:,:,:,None],T[None,None,:,:]],axis=2)
            predicted^=np.bitwise_xor.reduce(M[D[None,:,:,None],v[:,None,:,:]],axis=2)
    assert np.array_equal(q,predicted)
    # Reconstruct each projection from the actual off-diagonal response blocks.
    X=q.reshape(11,2*r,11,r).transpose(2,0,1,3)[mask]
    A=X[:,1::2,:]^M[3,X[:,0::2,:]];B=X[:,1::2,:]^M[2,X[:,0::2,:]]
    for e,P in enumerate(Ps):
        recovered=[]
        for J,V in zip(Js,(A,B)):
            recovered.append(np.bitwise_xor.reduce(M[J[e,:,None,None],V],axis=0))
        a,b=parts(P,r)
        assert np.array_equal(a,recovered[0]) and np.array_equal(b,recovered[1])
    T=np.stack((q&1,q>>1),axis=-1).reshape(n,n).T
    R=max(rank2(T[i*2*r:(i+1)*2*r,j*2*r:(j+1)*2*r]) for i in range(11) for j in range(11) if i!=j)
    assert all(rank2(P)<=2*int(w)*R for P,w in zip(Ps,weights))
    assert sum(map(rank2,Ps))<=2*int(sum(weights))*R
    return R
BND=B
# All binary 2x2 idempotents, at every single chord. Then every pair of
# noncommuting nonzero rank-one projections, on two fixed chords.
projs=[]
for bits in product(range(2),repeat=4):
    P=np.array(bits,dtype=np.uint8).reshape(2,2)
    if np.array_equal(P@P%2,P):projs.append(P)
assert len(projs)==8
count=0
for e in range(20):
    for P in projs:
        ps=[np.zeros((2,2),dtype=np.uint8) for _ in C];ps[e]=P;direct(ps,1);count+=1
noncomm=0
for P,Q in product(projs,repeat=2):
    if np.array_equal(P@Q%2,Q@P%2):continue
    ps=[np.zeros((2,2),dtype=np.uint8) for _ in C];ps[0]=P;ps[1]=Q;direct(ps,1);noncomm+=1
# Genuine inter-lane, noncommuting projections on 2 and 3 GF4 lanes.
for r in (2,3):
    n=2*r;P=np.zeros((n,n),dtype=np.uint8);Q=P.copy()
    P[0,0]=P[0,2]=1;Q[2,2]=Q[2,0]=1
    assert np.array_equal(P@P%2,P) and np.array_equal(Q@Q%2,Q) and not np.array_equal(P@Q%2,Q@P%2)
    ps=[P if i%2 else Q for i in range(20)];print('r=',r,'max conditional binary error rank=',direct(ps,r))
print('single chord tests:',count,'noncommuting pair tests:',noncomm,'all assertions passed')
