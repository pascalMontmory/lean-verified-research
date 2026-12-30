# SPDX-License-Identifier: Apache-2.0
from collections import defaultdict, Counter
from fractions import Fraction as F
from itertools import product, combinations_with_replacement
from math import factorial, prod
from functools import lru_cache
import random

# Key for log: (a,b,l) = row degree, column degree, nonconstant-cell degree.
def log_types(U,d):
    p={(0,0):1}; out={}
    for l in range(1,2*d+1):
        q=defaultdict(int)
        for (a,b),v in p.items():
            for (i,j),w in U.items():
                if a+i<=d and b+j<=d: q[a+i,b+j]+=v*w
        p={k:v for k,v in q.items() if v}
        for (a,b),v in p.items(): out[a,b,l]=F((-1)**(l-1)*v,l)
    return out

def profiles(types,target,side):
    @lru_cache(None)
    def go(i,remaining):
        if i==len(types): return [()] if remaining==0 else []
        step=types[i][side]
        return [(n,)+tail for n in range(remaining//step+1)
                for tail in go(i+1,remaining-n*step)]
    return go(0,target)

def compressed(R,C,k,U,alpha,beta,d):
    lamb=log_types(U,d)
    mixed=[t for t in lamb if t[0] and t[1]]
    row=mixed+[t for t in lamb if t[0] and not t[1]]
    col=mixed+[t for t in lamb if t[1] and not t[0]]
    def aggregate(types,targets,side):
        ans=defaultdict(F)
        groups=sorted(Counter(targets).items())
        choices=[list(combinations_with_replacement(profiles(types,v,side),n))
                 for v,n in groups]
        for blocks in product(*choices):
            ps=[p for block in blocks for p in block]
            mult=prod(factorial(len(block))//prod(factorial(n) for n in Counter(block).values())
                      for block in blocks)
            totals=[sum(p[i] for p in ps) for i in range(len(types))]
            lsum=sum(t[2]*n for t,n in zip(types,totals)
                     if side==0 or not t[0])
            if lsum>R*C: continue
            weight=F(mult)
            for i,(t,n) in enumerate(zip(types,totals)):
                coeff=(lamb[t] if side==0 else 1) if i<len(mixed) else ((C if side==0 else R)*lamb[t])
                weight*=coeff**n
            weight/=prod(factorial(n) for p in ps for n in p)
            ans[tuple(totals[:len(mixed)]),lsum]+=weight
        return ans
    A=aggregate(row,alpha,0); B=aggregate(col,beta,1)
    D=factorial(2*d)**((d+1)*(R+C))
    terms=[]
    for (m,l),a in A.items():
        for (m2,h),b in B.items():
            if m!=m2 or l+h>R*C: continue
            term=a*b*prod(factorial(v) for v in m)*k**(R*C-l-h)
            assert (D*term).denominator==1
            terms.append(int(D*term))
    return D,terms

def direct(R,C,k,U,alpha,beta):
    P={(0,)*(R+C):1}
    for i,j in product(range(R),range(C)):
        Q=defaultdict(int)
        for e,v in P.items():
            Q[e]+=k*v
            for (a,b),w in U.items():
                if e[i]+a<=alpha[i] and e[R+j]+b<=beta[j]:
                    f=list(e);f[i]+=a;f[R+j]+=b
                    Q[tuple(f)]+=v*w
        P=Q
    return P.get(alpha+beta,0)

if __name__=='__main__':
    rng=random.Random(20261230); count=zeros=neg=cong=0
    for d,R,C in [(1,2,2),(2,1,1),(2,1,2),(2,2,1),(2,2,2),(3,1,2),(3,2,1),(2,0,2),(2,2,0)]:
        for trial in range(12):
            k=rng.choice([-1,0,1]); U={}
            for a,b in product(range(d+1),repeat=2):
                if a+b and rng.random()<.30: U[a,b]=rng.choice([-2,-1,1,2])
            for rep in range(8):
                alpha=tuple(rng.randrange(d+1) for _ in range(R)); beta=tuple(rng.randrange(d+1) for _ in range(C))
                D,terms=compressed(R,C,k,U,alpha,beta,d)
                z=direct(R,C,k,U,alpha,beta)
                assert sum(terms)==D*z,(d,R,C,k,U,alpha,beta,z)
                count+=1; zeros+=k==0; neg+=z<0
                v=(D&-D).bit_length()-1; odd=D>>v
                for precision in (1,3,7):
                    modulus=1<<(precision+v); u=pow(odd,-1,modulus)
                    assert sum((u*t)%modulus for t in terms)%modulus==(z<<v)%modulus
                    cong+=1
    print(dict(coefficients=count,zero_constants=zeros,negative_coefficients=neg,dyadic_congruences=cong))
