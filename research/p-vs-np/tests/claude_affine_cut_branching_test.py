# SPDX-License-Identifier: Apache-2.0
"""Exact checks of affine-cut separation, integer greedy selection and guards.
Not a simulation of the full tensor network or a Lean proof.
"""
from collections import Counter
from itertools import product
from random import Random

def triples(C):
    return [(s,u,v) for s,u,v in product(range(C),repeat=3) if s!=u and s!=v]

def cuts(a):
    C=1<<a
    return [tuple(((x&h).bit_count()&1)^b for x in range(C)) for h in range(C) for b in (0,1)]

def active(cut,t):
    s,u,v=t
    return cut[s]==1 and cut[u]==cut[v]==0

def greedy(a):
    C=1<<a; T=256*a; ts=triples(C); cs=cuts(a)
    incidence=[[int(active(c,t)) for t in ts] for c in cs]
    r=[14 if u==v else 15 for s,u,v in ts]
    count=[0]*len(ts); selected=[]
    assert (1<<(T//16))*sum(z**T for z in r)<16**T
    for j in range(T):
        # Common denominator 2^(j+1) * 16^(T-j-1) is omitted.
        base=[(1<<(j-count[i]))*z**(T-j-1) for i,z in enumerate(r)]
        # Candidate with I=1 has factor one, otherwise factor two.
        scores=[sum(w for w,x in zip(base,row) if x) for row in incidence]
        idx=max(range(len(cs)),key=lambda i:scores[i])
        before=sum((1<<(j-count[i]))*z**(T-j) for i,z in enumerate(r))
        after_num=2*sum(base)-scores[idx]
        # after / (2^(j+1) 16^(T-j-1)) <= before / (2^j 16^(T-j)).
        assert 8*after_num<=before
        selected.append(cs[idx]); count=[c+x for c,x in zip(count,incidence[idx])]
    assert min(count)>=T//16
    return selected,len(ts),T

def greedy_stronger(a):
    # p>=3/32, same energy decrement if ineligible energy <= E/4.
    C=1<<a; T=1024*a; target=3*T//32; ts=triples(C); cs=cuts(a)
    incidence=[[int(active(c,t)) for t in ts] for c in cs]
    r=[30 if u==v else 31 for s,u,v in ts]
    count=[0]*len(ts); selected=[]
    assert 4**target*sum(z**T for z in r)<3**target*32**T
    past=[1]*len(ts)
    for j in range(T):
        powers={z:z**(T-j-1) for z in (30,31)}
        base=[past[i]*powers[z] for i,z in enumerate(r)]
        scores=[sum(w for w,x in zip(base,row) if x) for row in incidence]
        idx=max(range(len(cs)),key=lambda i:scores[i])
        before=sum(base[i]*z for i,z in enumerate(r))
        after_num=4*sum(base)-scores[idx]
        assert 8*after_num<=before
        selected.append(cs[idx]); count=[c+x for c,x in zip(count,incidence[idx])]
        past=[p*(3 if x else 4) for p,x in zip(past,incidence[idx])]
    assert min(count)>=target
    return selected,len(ts),T

def guard_test(cs, pden, rng, pnum=1, lossden=2, Mmult=None):
    C=len(cs[0]); ts=triples(C)
    # Model of Step 4/6: eligible weights and arbitrary ineligible weights,
    # at most E/2, and nonnegative energy <= E. Use integer weights.
    eligible=[(rng.choice(ts),rng.randrange(0,40)) for _ in range(50)]
    good=sum(w for _,w in eligible); bad=rng.randrange(good//(lossden-1)+1)
    E=good+bad+rng.randrange(0,80)
    if E==0: E=1
    en=good+bad; A=17; alpha=12; alphap=5
    active_weights=[sum(w for t,w in eligible if active(c,t)) for c in cs]
    assert lossden*sum(active_weights)*pden >= pnum*len(cs)*(lossden*en-E)
    Mmult=4*pden if Mmult is None else Mmult
    M=Mmult*A
    Ep=E-E//M
    # Pick a nonnegative integral slack e <= E/(4*pden).
    e=E//Mmult
    theta=A*Ep-e
    f=[A*en-u for u in active_weights]
    good_indices=[i for i,x in enumerate(f) if x<=theta]
    assert good_indices
    first=good_indices[0]
    selected=[i for i,x in enumerate(f) if x<=theta and all(v>theta for v in f[:i])]
    assert selected==[first]
    # Test both branches against the weighted energy hypothesis from Step 5.
    bound=f[first]+e
    out=rng.randrange(bound//alpha+1)
    inward=rng.randrange((bound-alpha*out)//alphap+1)
    assert alpha*out+alphap*inward<=A*Ep
    assert (out<=Ep) or (inward<Ep)
    # For exact real/dyadic contraction values, guards partition before summing.
    vals=[rng.randrange(-5,6) for _ in range(4)]
    old=sum(vals)
    outs=[rng.randrange(2*Ep+1) for _ in f]; outs[first]=out
    # Sum all guarded pieces, including those that must contribute zero.
    new=0
    prior_failed=True
    for i,fi in enumerate(f):
        gate=prior_failed and fi<=theta
        new+=sum(v*int(gate and outs[i]<=Ep)+v*int(gate and outs[i]>Ep) for v in vals)
        prior_failed=prior_failed and fi>theta
    assert old==new
    return int(out<=Ep),int(out>Ep)

def main():
    cnt=Counter(); rng=Random(20261225)
    assert (1<<19)*15**256 < 16**256
    for a in range(1,6):
        cs=cuts(a); C=1<<a
        for s,u,v in triples(C):
            hits=sum(active(c,(s,u,v)) for c in cs)
            assert hits*(4 if u==v else 8)==len(cs)
            cnt['exact_affine_triples']+=1
        for _ in range(120):
            aout,ain=guard_test(cs,8,rng); cnt['exact_guards']+=1
            cnt['outward']+=aout; cnt['inward']+=ain
    for a in (1,2,3):
        cs,num,T=greedy(a)
        cnt['greedy_steps']+=T; cnt['greedy_triples']+=num
        for _ in range(120):
            aout,ain=guard_test(cs,16,rng); cnt['sampled_guards']+=1
            cnt['outward']+=aout; cnt['inward']+=ain
    assert (1<<3)*4**96*31**1024 < 3**96*32**1024
    for a in (1,2):
        cs,num,T=greedy_stronger(a)
        cnt["stronger_greedy_steps"]+=T; cnt["stronger_greedy_triples"]+=num
        for _ in range(30):
            aout,ain=guard_test(cs,32,rng,pnum=3,lossden=4,Mmult=32)
            cnt["stronger_guards"]+=1; cnt["outward"]+=aout; cnt["inward"]+=ain
    print(dict(cnt))
if __name__=='__main__': main()
