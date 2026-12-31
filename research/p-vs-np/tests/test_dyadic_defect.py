from itertools import product, combinations
from math import prod
from random import Random
from collections import Counter

# Rows and columns contain pairs; H is their scalar product.
def count_even(rows, cols, deleted):
    R = Counter((a&1,b&1) for a,b in rows)
    C = Counter((a&1,b&1) for a,b in cols)
    def H(i,j): return sum(x*y for x,y in zip(rows[i],cols[j]))
    return sum(u*v for p,u in R.items() for q,v in C.items()
               if sum(x*y for x,y in zip(p,q))%2==0)-sum(H(i,j)%2==0 for i,j in deleted)

# Enumerate subsets by their canonical sorted coordinate lists (relative frame).
# Expand signed binary digits and collect coefficients by total exponent.
def signed(rows, cols, deleted, T, frame):
    n=len(rows)
    H=lambda i,j: sum(x*y for x,y in zip(rows[i],cols[j]))
    E=count_even(rows,cols,deleted)
    cells=sorted((i^frame,j^frame) for i in range(n) for j in range(n)
                 if (i,j) not in deleted)
    bins=[0]*T
    for s in range(min(T-1,len(cells))+1):
        if s<E: continue
        for chosen in combinations(cells,s):
            hs=[H(i^frame,j^frame) for i,j in chosen]
            if sum(h%2==0 for h in hs)!=E: continue
            terms=[]
            for h in hs:
                q=(h-h%2)//2
                terms.append([(e+1,1 if q>0 else -1) for e in range(abs(q).bit_length()) if (abs(q)>>e)&1])
            for choices in product(*terms):
                exp=sum(e for e,sgn in choices)
                if exp<T: bins[exp]+=prod(sgn for e,sgn in choices)
    return sum(c<<e for e,c in enumerate(bins)),tuple(bins)

def check(rows,cols,A,Ts,stats):
    n=len(rows); H=lambda i,j: sum(x*y for x,y in zip(rows[i],cols[j]))
    hs=[H(i,j) for i in range(n) for j in range(n) if (i,j) not in A]
    ref=prod(hs)
    assert count_even(rows,cols,A)==sum(h%2==0 for h in hs)
    stats['counts']+=1;stats['zero']+=ref==0;stats['negative']+=ref<0
    for T in Ts:
        weights=[];bins0=None
        for c in range(n):
            w,bins=signed(rows,cols,A,T,c)
            assert w%(1<<T)==ref%(1<<T)
            if bins0 is None: bins0=bins
            else: assert bins0==bins
            weights.append(w);stats['frames']+=1
        # All N frames appear; denominator needs k extra bits.
        assert (sum(weights)-n*ref)%(n*(1<<T))==0
        stats['scales']+=1

stats=Counter(); pairs=list(product(range(-1,2),repeat=2))
for flat in product(list(product(range(2),repeat=2)),repeat=4):
    R=flat[:2]; C=flat[2:]; edges=list(product(range(2),repeat=2))
    for mask in range(16):
        A={e for j,e in enumerate(edges) if mask>>j&1}
        check(R,C,A,(1,2,4,6),stats)
rng=Random(311226)
for _ in range(40):
    R=[tuple(rng.randrange(-15,16) for _ in range(2)) for i in range(4)]
    C=[tuple(rng.randrange(-15,16) for _ in range(2)) for i in range(4)]
    A={e for e in product(range(4),repeat=2) if rng.random()<0.45}
    check(R,C,A,(3,5,7),stats)
# Odd-only instances force many optional deviations; no even-factor shortcut.
for _ in range(12):
    R=[(2*rng.randrange(-5,6)+1,2*rng.randrange(-5,6)) for i in range(4)]
    C=[(2*rng.randrange(-5,6)+1,2*rng.randrange(-5,6)) for i in range(4)]
    check(R,C,set(),(2,4,5),stats)
print(dict(stats))
