"""Directed integer enclosures. S=10^14. Candidate speeds are in mm/s."""
from signed import S,Table,up,isqrt,bisect_left,bisect_right,point
from functools import lru_cache

def bounds(tab,l,h):
    i=max(0,bisect_left(tab.hi,max(l,0))-1)
    j=min(len(tab.vol),bisect_right(tab.lo,h))
    assert i<j and h>=0 and l<=tab.hi[-1]
    sub=tab.vol[i:j]
    return S*S//max(b for a,b in sub),up(S*S,min(a for a,b in sub))

@lru_cache(maxsize=256)
def shell(tab,Y,n): # Y=V^2*S. Return bounds on ∫rho dy /100, y=(r/B)^2
    assert Y>=100*S
    width=Y-100*S
    a=b=0
    for i in range(n):
        low=50*S*width*(n-i-1)//(100*S*n+width*(i+1))
        high=up(50*S*width*(n-i),100*S*n+width*i)
        l,h=bounds(tab,low,high)
        a+=l; b+=h
    return a*width//(100*n*Y),up(b*width,100*n*Y)

@lru_cache(maxsize=50)
def core(tab,Y,n):
    # For any smaller V, density >= prefix-based minimum.
    # For any larger V, density <= suffix-based maximum.
    out=[]
    for i in range(n):
        low=Y*(2*n-i-1)//(2*n)-50*S
        high=up(Y*(2*n-i),2*n)-50*S
        a=max(0,bisect_left(tab.hi,low)-1)
        b=min(len(tab.vol),bisect_right(tab.lo,high))
        assert a<b and low<=tab.hi[-1] and high>=0
        out.append((S*S//tab.prefix[b-1],up(S*S,tab.suffix[a])))
    return out

def side(tab,k,vl,vh,n,upper):
    # On a whole V box: normalized core integrand decreases with V at fixed density.
    Y=vl if upper else vh
    outer=shell(tab,vh if upper else vl,n)[upper]
    terms=[(pair[upper],n-i-1+upper) for i,pair in enumerate(core(tab,Y,n))]
    def calc(U):
        c=d=0
        U2=U*U*(S//1000000)
        for rho,j in terms:
            vel=isqrt(S*(U2+2*k*Y*j//n)) if not upper else isqrt(S*(U2+up(2*k*Y*j,n)))+1
            q=rho*vel
            c+=q
            d+=q*j
        div=up if upper else int.__floordiv__
        C=div(c,n*Y)
        return C+div(outer*U,1000),div(d,n*n*Y),C
    return calc

def tests(tab,k,vl,vh,n,M):
    lo=side(tab,k,vl,vh,n,False)
    hi=side(tab,k,vl,vh,n,True)
    # Strictly bracket every possible U in this V box by signs of total mass.
    def limit(fn,cut,upper):
        l,r=0,120000
        while r-l>1:
            t=(l+r)//2
            if (fn(t)[0]<=cut if upper else fn(t)[0]<cut):l=t
            else:r=t
        return r if upper else l
    a=limit(hi,M[0],False)
    b=limit(lo,M[1],True)
    assert a<=b
    if a: assert hi(a)[0]<M[0]
    if b<120000: assert lo(b)[0]>M[1]
    return a,b,lo(a)[1] if a else 0,hi(b)[1] if b<120000 else 100*S

def study(cold,hot,k,n,ppm=0,dry=False):
    v0=cold.lo[6000]+50*S,cold.hi[6000]+50*S
    ref=[side(cold,k,*v0,n,i)(50000) for i in [False,True]]
    M,D,C=zip(*ref)
    if dry:
        assert not ppm
    elif not ppm:
        l,r,d,e=tests(hot,k,*v0,n,M)
        assert e<D[0]
        print('at V0: U mm/s',l,r,'equality angular increase ppm',
            (D[0]-e)*10**6//(M[1]-D[0]),up((D[1]-d)*10**6,M[0]-D[1]),flush=True)
    else:
        D=(D[0]-up(ppm*(M[1]-D[0]),10**6),D[1]-ppm*(M[0]-D[1])//10**6)
    print('shape',k,'angular ppm',ppm,'rings',n,'M,D,C scaled by S',M,D,C,flush=True)
    # Every physical candidate has 10<V<78 from the axis work.
    assert hot.hi[-1]+50*S < 78**2*S
    def box(a,b,res):
        return tests(hot,k,point(a)[0],point(b)[1],res,M)
    possible=[]
    def visit(a,b):
        res=min(n,256 if b-a>500 else 1024 if b-a>100 else 4096 if b-a>25 else n)
        u,z,l,h=box(a,b,res)
        if l>D[1] or h<D[0]:return
        if b-a<=5:
            possible.append((a,b,u,z))
            return
        mid=(a+b)//2
        visit(a,mid);visit(mid,b)
    # 78 can put the work outside the table. Cap using min integer upper speed.
    vmax=isqrt((hot.hi[-1]+50*S)*1000000//S)+1
    print('max bound',vmax,flush=True)
    visit(10000,vmax)
    assert possible
    a,b=possible[0][0],possible[-1][1]
    u,z=min(x[2] for x in possible),max(x[3] for x in possible)
    print('V range',a,b,'U range',u,z,'boxes',len(possible),flush=True)
    # The bracket must have opposite strict signs on its two faces.
    left=box(a,a,n); right=box(b,b,n)
    assert left[2]>D[1] and right[3]<D[0]
    assert 0<u<=z<120000
    assert point(b)[1]-50*S<hot.lo[-1]
    assert side(hot,k,point(a)[0],point(b)[1],n,True)(0)[0]<M[0]
    assert side(hot,k,point(a)[0],point(b)[1],n,False)(120000)[0]>M[1]
    if not dry: assert point(b)[1]<v0[0] if not ppm else point(a)[0]>v0[1]
    print('side checks',left,right,flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    cold,hot=Table(0),Table(2450)
    for n in (4096,8192):
        for k in (0,1):
            for ppm in (0,200):study(cold,hot,k,n,ppm)
    print("OK")
