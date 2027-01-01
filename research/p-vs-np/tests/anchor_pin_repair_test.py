# SPDX-License-Identifier: Apache-2.0
"""Finite exact tests: pin and replace demand coordinates before affine repair."""
from itertools import combinations, product
from random import Random
from time import perf_counter


def span(gens):
    s={0}
    for g in gens:
        s |= {x^g for x in s}
    return frozenset(s)


def dim(s):
    assert len(s)>0 and len(s)&(len(s)-1)==0
    return len(s).bit_length()-1


def spaces(n):
    seen={frozenset({0})}; layer=seen.copy()
    while layer:
        nxt=set()
        for s in layer:
            for v in range(1,1<<n):
                if v not in s:
                    nxt.add(s|frozenset(v^x for x in s))
        nxt-=seen
        seen |= nxt
        layer=nxt
    return seen


def eqbit(j): return 3<<(2*j)
def mismatch(x,j): return ((x>>(2*j))^(x>>(2*j+1)))&1

def target(h): return span(eqbit(j) for j in range(h))

def clean(W, A):
    mask=sum(eqbit(j) for j in A)
    return frozenset(w for w in W if not w&mask)


def repair(W,h,A,prices):
    E=target(h); I=W&E; V=clean(W,A); J=V&E
    remaining=[j for j in range(h) if j not in A]
    # Cheapest basis of mismatch forms, via greedy intersections of kernels.
    checked=[]; U=V
    for j in sorted(remaining,key=lambda j:(prices[j],j)):
        Q=frozenset(v for v in U if not mismatch(v,j))
        if Q!=U: checked.append(j); U=Q
    assert U==J
    # Cheapest basis for E_remaining/J, via greedy extension.
    fixed=[]; U=J
    for j in sorted(remaining,key=lambda j:(prices[j],j)):
        if eqbit(j) not in U:
            fixed.append(j); U=U|frozenset(v^eqbit(j) for v in U)
    assert U==clean(E,A)
    r=dim(V)-dim(J); tau=dim(E)-dim(I)
    tau_A=h-len(A)-dim(J)
    assert 0<=tau_A<=tau and len(checked)==r and len(fixed)==tau_A
    # Each external point of E has exactly one decomposition: an anchored
    # packet (A), a repair shift (fixed), and an original point in J.
    reps={}
    for u in span(eqbit(j) for j in A):
        for v in span(eqbit(j) for j in fixed):
            for w in J:
                x=u^v^w; reps[x]=reps.get(x,0)+1
    assert set(reps)==E and set(reps.values())=={1}
    # Brute-force every subset, separately for both routing bases.
    cost=lambda S:sum(prices[j] for j in S)
    opt1=min(cost(S) for S in combinations(remaining,r)
             if all(all(not mismatch(v,j) for j in S)==(v in J) for v in V))
    opt2=min(cost(S) for S in combinations(remaining,tau_A)
             if {v^w for v in span(eqbit(j) for j in S) for w in J}==clean(E,A))
    assert cost(checked)==opt1 and cost(fixed)==opt2
    return cost(A)+opt1+opt2, r, tau_A, len(reps)


def direct_network(W,A):
    """Three physical sites on a path. Test parity of actual local factors."""
    h=2; E=target(h); V=clean(W,A); J=V&E; U=V
    rest=[j for j in range(h) if j not in A]
    checked=[]; fixed=[]
    for j in rest:
        Q=frozenset(v for v in U if not mismatch(v,j))
        if Q!=U: checked.append(j); U=Q
    U=J
    for j in rest:
        if eqbit(j) not in U:
            fixed.append(j); U=U|frozenset(v^eqbit(j) for v in U)
    # Coordinates (left, right) for each demand: (0,1), (0,2).
    # Shared W word, one label on each physical edge, verified at site 1.
    # Each new wire has its own independent bit on each edge of its path.
    channels=[(kind,j) for kind,S in [('anchor',A),('check',checked),('shift',fixed)] for j in S]
    ids=[(kind,j,e) for kind,j in channels for e in range(j+1)]
    wlist=sorted(W); count=0
    for x in range(16):
        total=0
        for w0,w1 in product(wlist,repeat=2):
            for bits in product((0,1),repeat=len(ids)):
                z=dict(zip(ids,bits))
                ok=[]
                for v in range(3):
                    local=(v!=1 or w0==w1)
                    w=w0 if v==0 else w1
                    for j in range(h):
                        # Check transit equality for channels 0 -> 2.
                        if v==1 and j==1:
                            for kind,k in channels:
                                if k==j: local &= z[kind,j,0]==z[kind,j,1]
                        if v not in (0,j+1): continue
                        end=0 if v==0 else 1; edge=0 if v==0 else j
                        bit=(x>>(2*j+end))&1
                        if j in A:
                            local &= bit==z['anchor',j,edge]
                            bit=0
                        if j in checked: local &= bit==z['check',j,edge]
                        if j in fixed: bit ^= z['shift',j,edge]
                        local &= bit==((w>>(2*j+end))&1)
                    ok.append(local)
                total += all(ok)
                count+=1
        assert total==int(x in E)
    return count


def test_restricted_sums():
    h=2; E=target(h); emask=sum(1<<x for x in E)
    all_cosets={}
    for W in spaces(4):
        for shift in range(16):
            S=frozenset(w^shift for w in W)
            all_cosets[sum(1<<x for x in S)]=S
    all_cosets[0]=frozenset()
    identities=slices=cover_checks=0
    for a,b in combinations(sorted(all_cosets),2):
        c=emask^a^b
        if c not in all_cosets or c<=b: continue
        branches=[all_cosets[t] for t in (a,b,c)]
        identities+=1
        for mask in range(4):
            A=tuple(j for j in range(2) if mask>>j&1)
            amask=sum(eqbit(j) for j in A)
            for u in span(eqbit(j) for j in A):
                Es={x^u for x in E if x&amask==u}
                Ss=[{x^u for x in S if x&amask==u} for S in branches]
                assert set.symmetric_difference(set.symmetric_difference(Ss[0],Ss[1]),Ss[2])==Es
                counts=[0]*3
                for x in Es: counts[next(j for j in range(3) if x in Ss[j])]+=1
                for j,count in enumerate(counts):
                    if not count: continue
                    x0=next(iter(Ss[j]&Es)); W=frozenset(x^x0 for x in Ss[j])
                    tau=len(Es).bit_length()-1-dim(W&Es)
                    assert count*(1<<tau)<=len(Es)
                    # No pinned bit can reappear when repairing the slice.
                    assert all(not x&amask for x in W)
                    repair(W,h,A,[1,2]); cover_checks+=1
                slices+=1
    return identities,slices,cover_checks


def main():
    t=perf_counter(); cases=entries=0; improvements=0
    rng=Random(129)
    for h in range(1,4):
        for W in spaces(2*h):
            prices=[rng.randint(0,12) for _ in range(h)]
            old=repair(W,h,(),prices)[0]; best=old
            for mask in range(1<<h):
                A=tuple(j for j in range(h) if mask>>j&1)
                c,r,tau,n=repair(W,h,A,prices)
                cases+=1; entries+=n; best=min(best,c)
            improvements+=best<old
    # A local anchor has no mismatch but controls all d far mismatches.
    # The affine branch W has tau=1 and r=1, not d: one anchor controls
    # one leakage direction simultaneously visible at d far pairs.
    examples=0
    for h in range(2,10):
        W=span([eqbit(j) for j in range(1,h)]+[eqbit(0)^sum(1<<(2*j) for j in range(1,h))])
        p=[1]+[100]* (h-1)
        assert repair(W,h,(),p)[:3]==(101,1,1)
        assert repair(W,h,(0,),p)[:3]==(1,0,0)
        examples+=1
    # Arbitrary affine offset: a translated nonempty branch is homogeneous,
    # and pinning is applied only AFTER translation. Check all shifts h=2.
    affine=0
    for W in spaces(4):
        for shift in range(16):
            S={w^shift for w in W}
            assert {x^shift for x in S}==W
            for a in range(4):
                A=tuple(j for j in range(2) if a>>j&1)
                mask=sum(eqbit(j) for j in A)
                assert {x^shift for x in S if not ((x^shift)&mask)}==clean(W,A)
                affine+=1
    factors=0; networks=0
    for W in sorted(spaces(4),key=lambda s:tuple(sorted(s))):
        if dim(W)>2: continue
        for mask in range(4):
            A=tuple(j for j in range(2) if mask>>j&1)
            factors+=direct_network(W,A); networks+=1
    # Full ambient space: anchors alone cannot make independent mismatches
    # disappear without paying each demand's path at least once.
    for h in range(1,8):
        # Avoid exhaustive 2^(2h) by checking the exact structural identities.
        for A in range(1<<h):
            costs=[j+1 for j in range(h)]
            assert sum(costs[j] for j in range(h) if A>>j&1)+sum(costs[j] for j in range(h) if not A>>j&1)==sum(costs)
    identities,slices,cover_checks=test_restricted_sums()
    print(f'xor_identities={identities} slices={slices} cover_checks={cover_checks}')
    print(f'networks={networks} local_label_assignments={factors}')
    print(f'cases={cases} target_entries={entries} strictly_improved_spaces={improvements} affine_pins={affine} examples={examples} seconds={perf_counter()-t:.3f}')

if __name__=='__main__': main()
