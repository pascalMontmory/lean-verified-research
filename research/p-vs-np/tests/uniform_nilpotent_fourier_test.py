# Exact modular tests for the uniform rectangle compiler, 2026-12-30.
from itertools import product
from math import factorial
from collections import defaultdict
import random

class Ring:
    def __init__(self, K, m):
        self.M=1<<K; self.m=m; self.q=(1<<m)-1
        self.f={2:(1,1),3:(1,1,0),4:(1,1,0,0)}[m]
        self.zero=self.s(0); self.one=self.s(1)
        z=(0,1)+(0,)*(m-2); r=z
        # Hensel iteration; each step doubles the number of correct bits.
        for _ in range(K.bit_length()+1):
            e=self.add(self.pow(r,self.q),self.s(-1))
            r=self.mul(r,self.add(self.one,self.scale(e,-pow(self.q,-1,self.M))))
        assert self.pow(r,self.q)==self.one
        self.roots=[self.pow(r,j) for j in range(self.q)]
        assert len({tuple(a%2 for a in v) for v in self.roots})==self.q
        assert all(self.sum(self.roots[(a*j)%self.q] for j in range(self.q)) == (self.s(self.q) if a==0 else self.zero) for a in range(self.q))
    def s(self,n): return (n%self.M,)+(0,)*(self.m-1)
    def add(self,a,b): return tuple((x+y)%self.M for x,y in zip(a,b))
    def scale(self,a,k): return tuple(x*k%self.M for x in a)
    def mul(self,a,b):
        m=self.m; c=[0]*(2*m-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): c[i+j]+=x*y
        for i in range(2*m-2,m-1,-1):
            for j,f in enumerate(self.f): c[i-m+j]-=c[i]*f
        return tuple(v%self.M for v in c[:m])
    def pow(self,a,n):
        r=self.s(1)
        while n:
            if n&1:r=self.mul(r,a)
            n//=2
            if n:a=self.mul(a,a)
        return r
    def sum(self,vs):
        r=self.zero
        for v in vs:r=self.add(r,v)
        return r
    def prod(self,vs):
        r=self.one
        for v in vs:r=self.mul(r,v)
        return r
    def coeffs(self,fn,indices,d):
        # Direct multidimensional inverse DFT, not symbolic coefficient extraction.
        vals=[(j,fn(tuple(self.roots[a] for a in j))) for j in product(range(self.q),repeat=d)]
        fac=pow(self.q,-d,self.M)
        return {n:self.scale(self.sum(self.mul(v,self.roots[-sum(a*b for a,b in zip(j,n))%self.q]) for j,v in vals),fac) for n in indices}

def local(R, vs, e, d, B):
    # d! B^d [X^e] exp(sum_a vs[a-1] X^a/B)
    E=[R.one]
    for i in range(1,e+1):
        E.append(R.sum(R.scale(R.mul(vs[b-1],E[i-b]),b*factorial(i-1)//factorial(i-b)*B**(b-1)) for b in range(1,i+1)))
    return R.scale(E[e],factorial(d)//factorial(e)*B**(d-e))

def direct(U,k,alpha,beta):
    r,c=len(alpha),len(beta); target=alpha+beta
    cur={(0,)*(r+c):1}
    for i in range(r):
        for j in range(c):
            nex=defaultdict(int)
            for state,w in cur.items():
                for (a,b),v in ({(0,0):k}|U).items():
                    if state[i]+a>alpha[i] or state[r+j]+b>beta[j]:continue
                    t=list(state);t[i]+=a;t[r+j]+=b;nex[tuple(t)]+=w*v
            cur=nex
    return cur.get(target,0)

def log_scaled(U,d,B,t,R):
    # B log(1+t U), with no division in the coefficient ring.
    power={(0,0):1}; A={}
    for l in range(1,2*d+1):
        nxt=defaultdict(int)
        for (i,j),v in power.items():
            for (a,b),w in U.items():
                if i+a<=d and j+b<=d:nxt[i+a,j+b]+=v*w
        power=nxt
        tl=R.pow(t,l)
        for ab,v in power.items():
            A[ab]=R.add(A.get(ab,R.zero),R.scale(tl,(-1)**(l-1)*(B//l)*v))
    return A

def compiler(U,k,alpha,beta,d,T):
    r,c=len(alpha),len(beta); B=factorial(2*d); D=factorial(d)**(r+c)*B**(d*(r+c)); v=(D&-D).bit_length()-1
    K=T+v; m=max(2,(max(r*c,r*d,c*d)+1).bit_length()); R=Ring(K,m)
    # Only weighted degrees compatible with target exponents can contribute.
    rows=[n for n in product(*(range(sum(alpha)//a+1) for a in range(1,d+1))) if sum(a*n[a-1] for a in range(1,d+1))==sum(alpha)]
    cols=[n for n in product(*(range(sum(beta)//a+1) for a in range(1,d+1))) if sum(a*n[a-1] for a in range(1,d+1))<=sum(beta)]
    F=R.coeffs(lambda z:R.prod(local(R,z,e,d,1) for e in alpha),rows,d)
    samples=[]
    for t in R.roots:
        A=log_scaled(U,d,B,t,R); get=lambda a,b:A.get((a,b),R.zero)
        G=R.coeffs(lambda w:R.prod(local(R,tuple(R.add(w[b-1],R.scale(get(0,b),r)) for b in range(1,d+1)),e,d,B) for e in beta),cols,d)
        out=R.zero
        for mu in rows:
            H=R.coeffs(lambda q:R.prod(R.pow(R.add(R.scale(get(a,0),c),R.sum(R.mul(get(a,b),q[b-1]) for b in range(1,d+1))),mu[a-1]) for a in range(1,d+1)),cols,d)
            for nu in cols:
                w=R.mul(F[mu],R.mul(H[nu],G[nu]))
                factor=B**(r*d-sum(mu)+sum(nu))
                for n in nu:factor*=factorial(n)
                out=R.add(out,R.scale(w,factor))
        samples.append(out)
        # Original t-specialization, independent cell DP.
        # coefficient is polynomial in t; test by doing the DP directly in the ring.
        cur={(0,)*(r+c):R.one}
        for i in range(r):
            for j in range(c):
                nex={}
                for state,w in cur.items():
                    for (a,b),v0 in ({(0,0):1}|U).items():
                        if state[i]+a>alpha[i] or state[r+j]+b>beta[j]:continue
                        s=list(state);s[i]+=a;s[r+j]+=b;s=tuple(s)
                        term=w if (a,b)==(0,0) else R.scale(R.mul(w,t),v0)
                        nex[s]=R.add(nex.get(s,R.zero),term)
                cur=nex
        assert out==R.scale(cur.get(alpha+beta,R.zero),D)
    out=R.zero
    for h in range(r*c+1):
        a=R.scale(R.sum(R.mul(s,R.roots[-j*h%R.q]) for j,s in enumerate(samples)),pow(R.q,-1,R.M))
        out=R.add(out,R.scale(a,k**(r*c-h)))
    Z=direct(U,k,alpha,beta)
    assert out==R.s(D*Z),(d,k,alpha,beta,out,R.s(D*Z))
    norm=R.scale(out,pow(D>>v,-1,R.M))
    assert norm==R.s((1<<v)*Z)
    for b in range(1,T+1):assert norm[0]%(1<<(v+b))==((1<<v)*Z)%(1<<(v+b))
    return len(samples),Z

if __name__=='__main__':
    rng=random.Random(20261230); cases=0;samples=0;negative=0;zero_k=0
    for d,count in [(1,24),(2,12),(3,2)]:
        for i in range(count):
            r,c=(1,1) if d==3 else rng.choice([(1,1),(1,2),(2,1),(2,2)])
            alpha=tuple(rng.randrange(d+1) for _ in range(r));beta=tuple(rng.randrange(d+1) for _ in range(c))
            if d==3:alpha=beta=(3,)
            U={(a,b):rng.randrange(-2,3) for a in range(d+1) for b in range(d+1) if a+b>0}
            k=rng.choice([-2,-1,0,1,2]); T=7
            n,Z=compiler(U,k,alpha,beta,d,T);cases+=1;samples+=n;negative+=Z<0;zero_k+=k==0
    print(dict(cases=cases,ring_specializations=samples,dyadic_congruences=7*cases,negative=negative,zero_k=zero_k))
