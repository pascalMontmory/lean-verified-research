# SPDX-License-Identifier: Apache-2.0
# Exact finite checks of the cut/quotient tradeoff. No asymptotic verification.
def rev(x,j):
    return int(f'{x:0{j}b}'[::-1],2) if j else 0

def width(j, pairs, d):
    n=1<<d
    parent=list(range(2*n)); size=[1]*(2*n)
    def root(x):
        while x!=parent[x]:
            parent[x]=parent[parent[x]]; x=parent[x]
        return x
    for a,b in pairs:
        a=root(a>>(j-d)); b=root(n+(b>>(j-d)))
        if a!=b:
            parent[b]=a; size[a]+=size[b]
    return max(size[i] for i in range(2*n) if parent[i]==i)

def check():
    # All 65536 retained subsets of 16 leaf pairs, for depth four.
    j=4; h=2; m=1<<h; pairs=[(x,rev(x,j)) for x in range(1<<j)]
    optimum=[0]*(2*m+1); count=0
    for mask in range(1<<len(pairs)):
        keep=[p for i,p in enumerate(pairs) if mask>>i&1]
        q=width(j,keep,h)
        assert 2*len(keep)<=m*q
        # exact sharper odd-width bound (integer component sizes)
        assert len(keep)*q<=2*m*(q*q//4)
        whole=max(width(j,keep,d) for d in range(j+1))
        if whole<=2*m:
            for cap in range(whole,2*m+1):
                optimum[cap]=max(optimum[cap],len(keep))
        count+=1
    assert all(optimum[2*r]==m*r for r in (1,2,4)), optimum
    # Aligned prefix buckets attain the bound simultaneously at every level.
    cases=0; levels=0
    for h in range(1,7):
        j=2*h; m=1<<h; pairs=[(x,rev(x,j)) for x in range(1<<j)]
        for t in range(h+1):
            r=1<<t
            keep=[(a,b) for a,b in pairs if a>>(h+t)==b>>(h+t)]
            assert len(keep)==m*r
            widths=[width(j,keep,d) for d in range(j+1)]
            assert max(widths)==2*r,(h,t,widths)
            cases+=1; levels+=j+1
    print('exhaustive masks:',count,'optima by width:',optimum[1:])
    print('aligned constructions:',cases,'levels:',levels)
if __name__=='__main__': check()
