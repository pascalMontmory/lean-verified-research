# SPDX-License-Identifier: Apache-2.0
from itertools import product, combinations
from collections import Counter

def next_color(a,b):
    return next(c for c in range(3) if c not in (a,b))
def encode(x):
    return tuple((i,x[i]) for i in range(2,len(x)) if x[i]!=next_color(x[i-2],x[i-1]))
def decode(n,a,b,code):
    x=[a,b]; d=dict(code)
    for i in range(2,n): x.append(d.get(i,next_color(x[-2],x[-1])))
    return tuple(x)
def edges(q):
    return {tuple(sorted((i,(i+j)%q))) for i in range(q) for j in (1,2)}-{(0,q-1)}
def path_defects(x):
    return sum(x[i]==x[i+j] for j in (1,2) for i in range(len(x)-j))
def term(x,E):
    z=sum(x[i]==x[j] for i,j in E)
    return (1,0,-1)[(x[0]-x[-1])%3]*(-1)**(len(E)-z)*2**z
def compressed(q,b):
    # Fix initial colour to zero by global translation, which cancels one factor of 3.
    E=edges(q); M=1<<b; total=0; accepted=0; examined=0
    for a in range(3):
        for k in range(min(q-2,2*(b-1))+1):
            for I in combinations(range(2,q),k):
                for vals in product(range(3),repeat=k):
                    code=tuple(zip(I,vals)); x=decode(q,0,a,code); examined+=1
                    if encode(x)!=code: continue
                    if sum(x[i]==x[j] for i,j in E)>=b: continue
                    total+=term(x,E); accepted+=1
    return total*pow(3,-(q-1),M)%M,accepted,examined

checks=0
for q in range(2,12):
    for x in product(range(3),repeat=q):
        C=encode(x); z=path_defects(x)
        assert len(C)<=2*z
        assert decode(q,*x[:2],C)==x
        checks+=1
print('Exact path reconstruction and bound checks:',checks)
for q in (6,9,12):
    E=edges(q); totals=Counter(); counts=Counter()
    for rest in product(range(3),repeat=q-1):
        x=(0,)+rest; z=sum(x[i]==x[j] for i,j in E)
        totals[z]+=term(x,E); counts[z]+=1
    for b in (1,2,3,4):
        M=1<<b; expected=sum(totals.values())*pow(3,-(q-1),M)%M
        result,accepted,examined=compressed(q,b)
        assert expected==result
        assert accepted==sum(v for z,v in counts.items() if z<b)
        print(q,b,result,accepted,examined)
