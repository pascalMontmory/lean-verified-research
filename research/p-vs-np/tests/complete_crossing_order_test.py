# Original exact test of the two complete orders in geometry.md (6), after C^-1.
# No internal state or multiplier index is pinned. Standalone Python, no dependencies.
from itertools import combinations, permutations, product
from functools import lru_cache
from math import comb

def energy(a): return sum(2*i+1 for i in a)
def bin2(n,k): return comb(n,k)%2 if n>=0 else comb(k-n-1,k)%2
@lru_cache(None)
def states(e):
    if e<0:return ()
    if e==0:return ((),)
    def go(rem,lo):
        if rem==0:yield ()
        for i in range(lo,(rem+1)//2):
            for t in go(rem-2*i-1,i+1):yield (i,)+t
    return tuple(go(e,0))
@lru_cache(None)
def f(J,A,B):
    a,b=set(A),set(B)
    common=sorted(a&b)
    req=[(0,j) for j in sorted(a-b)]+[(1,j) for j in sorted(b-a)]
    if len(req)>len(J) or (len(J)-len(req))%2:return 0
    val=0
    for subset in combinations(common,(len(J)-len(req))//2):
        ops=req+[(kind,j) for j in subset for kind in (0,1)]
        for perm in permutations(ops):
            val ^= int(all(bin2(j if kind==0 else -j-1,i) for i,(kind,j) in zip(J,perm)))
    return val

def C(I,J):
    return sum(all(bin2(i+j,i) for i,j in zip(I,p)) for p in permutations(J))%2

def invert(mat):
    n=len(mat);rows=[sum(x<<j for j,x in enumerate(r))|(1<<(n+i)) for i,r in enumerate(mat)]
    for j in range(n):
        k=next(i for i in range(j,n) if rows[i]>>j&1);rows[j],rows[k]=rows[k],rows[j]
        for i in range(n):
            if i!=j and rows[i]>>j&1:rows[i]^=rows[j]
    return [[rows[i]>>(n+j)&1 for j in range(n)] for i in range(n)]

@lru_cache(None)
def order(I,J,A,B,s,reverse=False):
    L=(energy(I)+energy(J))//2-1
    assert len(I)==len(J)
    if energy(A)!=energy(B):return 0,0
    count=0
    for a in range(L+1):
        if not bin2(L,a):continue
        e=energy(B)+(energy(I)-2*(s+1)-2*(L-a) if reverse else energy(J)+2*(s-a))
        for T in states(e):
            # Both coefficients have the prescribed exponents: the second is forced by equal external energy.
            if reverse:count+=f(J,A,T)&f(I,T,B)
            else:count+=f(I,A,T)&f(J,T,B)
    return count%2,count

def main():
    H2,E2,s=20,21,-12
    Is=tuple(a for e in range(H2+1) for a in states(e) if len(a)==4)
    P=((0,1,2,5),(0,1,3,4))
    assert Is==((0,1,2,3),(0,1,2,4),*P)
    mat=[[C(i,j) for j in Is] for i in Is];inv=invert(mat)
    assert all(sum(inv[i][k]*mat[k][j] for k in range(4))%2==int(i==j) for i,j in product(range(4),repeat=2))
    print('C',mat,'C inverse',inv)
    i=Is.index(P[0]); assert inv[i]==[0,1,1,0]
    cases=[('NAND',((0,2,7),(0,4,5)),((0,2,7),(0,3,6))),
           ('COPY',((0,1,6),(1,2,4)),((0,2,5),(0,1,6)))]
    checks=0
    for name,Bs,As in cases:
        assert len({energy(a) for a in (*As,*Bs)})==1 and max(map(energy,(*As,*Bs)))<=E2
        assert len({len(a) for a in (*As,*Bs)})==1
        print(name,'A,B energies',energy(As[0]),'indices z,x,y; count+,count-, first,second,full')
        for z,x,y in product(range(2),repeat=3):
            A,J,B=As[z],P[x],Bs[y]
            for I in Is:
                u,_=order(I,J,A,B,s);v,_=order(I,J,A,B,s,True)
                assert u^v==C(I,J)*int(A==B);checks+=1
            cp=sum(inv[i][k]*order(I,J,A,B,s)[1] for k,I in enumerate(Is))
            cm=sum(inv[i][k]*order(I,J,A,B,s,True)[1] for k,I in enumerate(Is))
            u,v=cp%2,cm%2;full=int(P[0]==J and A==B)
            assert u^v==full
            assert u==(int(z==1-(x&y)) if name=='NAND' else int(z==x==y));checks+=1
            print(f'{z}{x}{y}',cp,cm,u,v,full)
    print('16 inverse entries and',checks,'original/selected crossing identities verified')
    # Negative test: do not treat coefficients at the wrong total energy as legal.
    R=((0,1,6),(0,3,4)); Awrong=((0,3,5),(0,1,7))
    assert all(order(P[1],j,a,b,s)==(0,0) for a,j,b in product(Awrong,P,R))
    print('8 wrong-energy cases rejected')
    # On a boundary cube where each (T+,T-) equals (t,1), history S contributes [S subset of t].
    for r in range(1,5):
        n=1<<r; subset_masks=[sum(1<<S for S in range(n) if S&t==S) for t in range(n)]
        good=[w for w in range(1<<n) if all((w&m).bit_count()%2==int(t==0) for t,m in enumerate(subset_masks))]
        assert good==[(1<<n)-1]
    print('65812 coefficient vectors checked for r=1..4 (unique all-one vector at each r)')
if __name__=='__main__':main()
