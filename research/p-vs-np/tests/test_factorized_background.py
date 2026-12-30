from itertools import product
from math import prod
from random import Random

def parts(x):
    if not x:return 1,0,1
    v=(abs(x)&-abs(x)).bit_length()-1
    return 0,v,x//(1<<v)

def compressed(b,active,T):
    r,N=len(b),len(b[0]); M=N**(r-1); mod=1<<T
    allp=[parts(x) for row in b for x in row]
    actp=[parts(b[j][i]) for e in active for j,i in enumerate(e)]
    z=M*sum(p[0] for p in allp)-sum(p[0] for p in actp)
    v=M*sum(p[1] for p in allp)-sum(p[1] for p in actp)
    assert z>=0 and v>=0
    if z or v>=T:return 0
    a=pow(prod(p[2] for p in allp),M,mod)
    d=prod(p[2] for p in actp)%mod
    q=a*pow(d,-1,mod)%mod
    assert d*q%mod==a
    return (q<<v)%mod

def dense(b,active):
    return prod(prod(b[j][i] for j,i in enumerate(e)) for e in product(range(len(b[0])),repeat=len(b)) if e not in active)

rng=Random(311226); cases=checks=zero=negative=0
for r,N,bs in [(2,2,product(range(-2,3),repeat=4)),(3,2,([rng.randrange(-9,10) for _ in range(6)] for i in range(120))), (2,4,([rng.randrange(-9,10) for _ in range(8)] for i in range(120)))]:
    edges=list(product(range(N),repeat=r))
    for flat in bs:
        b=[flat[j*N:(j+1)*N] for j in range(r)]
        masks=range(1<<len(edges)) if N==2 and r==2 else [0,(1<<len(edges))-1]+[rng.randrange(1<<len(edges)) for _ in range(6)]
        for mask in masks:
            act={e for i,e in enumerate(edges) if mask>>i&1}
            D=dense(b,act); cases+=1;zero+=D==0;negative+=D<0
            for T in (1,2,3,5,8,13):
                assert compressed(b,act,T)==D%(1<<T);checks+=1
print(dict(cases=cases,checks=checks,zero=zero,negative=negative))
# polynomial coefficient comparison, direct multiply vs selection + factorized background
coeff_checks=0
for _ in range(100):
    N=2;r=2;edges=list(product(range(N),repeat=r)); b=[[rng.randrange(-4,5) for i in range(N)] for j in range(r)]
    cs=[tuple(rng.randrange(-3,4) for _ in range(3)) for e in edges]
    # choices constant, X, Y, XY
    dp={(0,)*4:1}
    for e,c in zip(edges,cs):
        new={}
        for a,w in dp.items():
            for choice,val in enumerate((b[0][e[0]]*b[1][e[1]],*c)):
                aa=list(a)
                if choice&1:aa[e[0]]+=1
                if choice&2:aa[2+e[1]]+=1
                aa=tuple(aa);new[aa]=new.get(aa,0)+w*val
        dp=new
    mod=256; ref={}
    for sel in product(range(4),repeat=4):
        a=[0]*4;act=set();w=1
        for e,c,s in zip(edges,cs,sel):
            if s:act.add(e);w*=c[s-1]
            if s&1:a[e[0]]+=1
            if s&2:a[2+e[1]]+=1
        a=tuple(a);ref[a]=(ref.get(a,0)+w*compressed(b,act,8))%mod
    assert ref=={a:w%mod for a,w in dp.items()};coeff_checks+=len(dp)
print(dict(coeff_checks=coeff_checks))
