# SPDX-License-Identifier: Apache-2.0
# Exact independent test of weighted normal-ordered products; no external libraries.
from itertools import combinations, product
from functools import lru_cache
from math import comb
from collections import defaultdict

def energy(a): return sum(2*r+1 for r in a)
def binom(n,k): return comb(n,k) if n>=0 else (-1)**k*comb(k-n-1,k)
def add(p,q,s=1):
    z=p.copy()
    for i,c in q.items():
        z[i]=z.get(i,0)+s*c
        if not z[i]: del z[i]
    return z

def mul(p,q):
    z=defaultdict(int)
    for i,c in p.items():
        for j,d in q.items(): z[i+j]+=c*d
    return {i:c for i,c in z.items() if c}

def shifted(p,h): return {i+h:c for i,c in p.items()}
def det(a):
    n=len(a)
    @lru_cache(None)
    def d(mask):
        if not mask:return 1
        i=n-mask.bit_count();out=0
        for j in range(n):
            if mask>>j&1:out+=(-1)**((mask&((1<<j)-1)).bit_count())*a[i][j]*d(mask^(1<<j))
        return out
    return d((1<<n)-1)

@lru_cache(None)
def direct_field(I,A,B):
    # Normal order by selecting distinct mandatory and optional operators.
    a,b=set(A),set(B)
    req=[(0,r) for r in sorted(a-b)]+[(1,r) for r in sorted(b-a)]
    if len(req)>len(I) or (len(I)-len(req))%2:return 0
    occ=set(B);sign=1
    for kind,r in reversed(req):
        sign*=(-1)**sum(j<r for j in occ)
        if kind:occ.remove(r)
        else:occ.add(r)
    assert occ==a
    ans=0
    for sub in combinations(sorted(a&b),(len(I)-len(req))//2):
        ops=req+[(kind,r) for r in sub for kind in (0,1)]
        ans+=det([[binom(r if kind==0 else -r-1,i) for kind,r in ops] for i in I])
    return sign*ans

@lru_cache(None)
def states(M):return tuple(t for k in range(M+1) for t in combinations(range(M),k))

# No intermediate states in this routine. Each operator consists of creation
# and annihilation coefficient vectors, plus a tag for its normal-ordered block.
def wick(blocks,A,B,M,weights=None,forbid=True,transform=None):
    if weights is None:weights=[1]*(len(blocks)-1)
    ops=[]
    for r in reversed(A):ops.append((-1,{}, {r:{0:1}}))
    for j,I in enumerate(blocks):
        # Move diagonal energy operators to the far right. Block j crosses
        # the diagonals lying to its left (prefix, not suffix).
        h=sum(weights[:j])
        for i in I:
            cv,av={},{}
            terms=(transform or {}).get((j,i),[(i,0,1)])
            for r in range(M):
                cp,ap={},{}
                for a,shift,c in terms:
                    cp=add(cp,{shift+h*(2*r+1):c*binom(r,a)})
                    ap=add(ap,{shift-h*(2*r+1):c*binom(-r-1,a)})
                if cp:cv[r]=cp
                if ap:av[r]=ap
            ops.append((j,cv,av))
    for r in B:ops.append((-2,{r:{0:1}},{}))
    n=len(ops)
    if n%2:return {}
    Q={}
    for i in range(n):
        ti,ci,ai=ops[i]
        for j in range(i+1,n):
            tj,cj,aj=ops[j];p={}
            if not (forbid and ti==tj and ti>=0):
                for r in ai.keys()&cj.keys():p=add(p,mul(ai[r],cj[r]))
            Q[i,j]=p
    @lru_cache(None)
    def pf(mask):
        if not mask:return {0:1}
        i=(mask&-mask).bit_length()-1;rem=mask^(1<<i);out={}
        for j in range(i+1,n):
            if rem>>j&1 and Q[i,j]:
                out=add(out,mul(Q[i,j],pf(rem^(1<<j))),(-1)**((rem&((1<<j)-1)).bit_count()))
        return out
    return shifted(pf((1<<n)-1),sum(weights)*energy(B))

def direct_two(I,J,A,B,M):
    p=defaultdict(int)
    for T in states(M):p[energy(T)]+=direct_field(I,A,T)*direct_field(J,T,B)
    return {i:c for i,c in p.items() if c}

def signed_order(I,J,A,B,s,reverse=False,use_wick=True):
    if energy(A)!=energy(B):return 0
    L=(energy(I)+energy(J))//2-1
    es=[energy(B)+(energy(I)-2*(s+1)-2*(L-a) if reverse else energy(J)+2*(s-a)) for a in range(L+1)]
    M=(max([0,energy(A),energy(B),*es])+1)//2
    # Direct enumerator restricts to demanded energy via recursive partitions,
    # avoiding all 2^M states in these validation cases.
    X,Y=(J,I) if reverse else (I,J)
    if use_wick:p=wick([X,Y],A,B,M)
    else:
        p={e:sum(direct_field(X,A,T)*direct_field(Y,T,B) for T in exact_states(e)) for e in set(es)}
    return sum((-1)**a*comb(L,a)*p.get(e,0) for a,e in enumerate(es))

@lru_cache(None)
def exact_states(e,lo=0):
    if e==0:return ((),)
    if e<0:return ()
    return tuple((r,)+t for r in range(lo,(e+1)//2) for t in exact_states(e-2*r-1,r+1))

def inverse_entry(I,J,H):
    k=len(I)
    d=(-1)**(k*(k-1)//2+sum(J))
    def v(K,I):return det([[(-1)**(r-i)*comb(r,i) if r>=i else 0 for i in I] for r in K])
    return d*sum(v(K,I)*v(K,J) for e in range(H+1) for K in exact_states(e) if len(K)==k)

def main():
    cnt=0
    # Exhaustive finite weighted product: every state on 3 modes, every
    # nonempty row subset of {0,1}, independent field evaluator.
    rows=[(0,),(1,),(0,1)]
    for I,J,A,B in product(rows,rows,states(3),states(3)):
        assert wick([I,J],A,B,3)==direct_two(I,J,A,B,3),(I,J,A,B)
        cnt+=1
    print('weighted two-block polynomials:',cnt)
    # Independent three-block test, nonuniform energy weights 2,3.
    cnt=0
    for I,J,K in product([(0,),(1,)],repeat=3):
        for A,B in product(states(2),repeat=2):
            p=defaultdict(int)
            for T,U in product(states(2),repeat=2):
                p[2*energy(T)+3*energy(U)]+=direct_field(I,A,T)*direct_field(J,T,U)*direct_field(K,U,B)
            assert wick([I,J,K],A,B,2,[2,3])=={i:c for i,c in p.items() if c}
            cnt+=1
    print('weighted three-block polynomials:',cnt)
    # Double Pascal filters inside the Pfaffian itself, using exact packed
    # exponents. The strides exceed all possible lower exponents in this test.
    H=6;M=3;Is=[i for i in states(M) if len(i)==2 and energy(i)<=H]
    def v(r,i):return (-1)**(r-i)*comb(r,i) if r>=i else 0
    cnt=0
    for pos,I,J,A,B in product(range(2),Is,Is,states(2),states(2)):
        transform={(pos,i):[(a,(2*r+1)*100000+(2*a+1)*1000,v(r,i)*v(r,a))
                  for r in range(M) for a in range(M) if v(r,i)*v(r,a)] for i in I}
        p=wick([I,J] if pos==0 else [J,I],A,B,M,transform=transform)
        grouped=defaultdict(dict)
        for exp,c in p.items():
            t=(exp+500)%1000-500;q=(exp-t)//1000;w,z=divmod(q,100)
            if w<=H and z<=H:
                sign=(-1)**(1+(z-2)//2)
                grouped[z]=add(grouped[z],{t:sign*c})
        for h in sorted(set(map(energy,Is))):
            direct={}
            for K in Is:
                if energy(K)!=h:continue
                pp=direct_two(K,J,A,B,M) if pos==0 else direct_two(J,K,A,B,M)
                direct=add(direct,pp,inverse_entry(I,K,H))
            assert grouped[h]==direct,(pos,I,J,A,B,h,grouped[h],direct)
            cnt+=1
    print('double-filtered inverse Pfaffian comparisons:',cnt)
    # Exact signed full orders, including the multiplier and inverse C.
    H,s=20,-12
    Is=tuple(a for e in range(H+1) for a in exact_states(e) if len(a)==4)
    P=((0,1,2,5),(0,1,3,4));idx=P[0]
    row=[inverse_entry(idx,J,H) for J in Is]
    assert all(sum(row[i]*(-1)**(6+sum(Is[i]))*det([[comb(r+c,r) for c in J] for r in Is[i]]) for i in range(len(Is)))==int(J==idx) for J in Is)
    print('signed inverse row:',row)
    checks=0
    for name,Bs,As in [('NAND',((0,2,7),(0,4,5)),((0,2,7),(0,3,6))),('COPY',((0,1,6),(1,2,4)),((0,2,5),(0,1,6)))]:
        table=[]
        for z,x,y in product(range(2),repeat=3):
            A,J,B=As[z],P[x],Bs[y]
            uv=[]
            for rev in (False,True):
                u=0
                for I,c in zip(Is,row):
                    if not c:continue
                    w=signed_order(I,J,A,B,s,rev)
                    assert w==signed_order(I,J,A,B,s,rev,False),(I,J,A,B,rev,w)
                    checks+=1;u+=c*w
                uv.append(u)
            assert uv[0]-uv[1]==int(idx==J and A==B),(name,z,x,y,uv)
            assert uv[0]%2==(int(z==1-(x&y)) if name=='NAND' else int(z==x==y))
            table.append(tuple(uv))
        print(name,table)
    print('signed full-order comparisons:',checks)
    # Omitting normal order produces a spurious vacuum contraction.
    assert wick([(0,1)],(),(),2)=={}
    assert wick([(0,1)],(),(),2,forbid=False)=={0:1}
    # From left to right the actual shells are (0,1); (1,0) is absent.
    # The unweighted total cannot distinguish the two ordered shell vectors.
    assert wick([(0,),(0,),(0,)],(0,),(),1,[1,1])=={1:1}
    assert direct_field((0,),(0,),(0,))*direct_field((0,),(0,),())*direct_field((0,),(),())==0
    assert direct_field((0,),(0,),())*direct_field((0,),(),(0,))*direct_field((0,),(0,),())==1
    print('two negative tests passed')
if __name__=='__main__':main()
