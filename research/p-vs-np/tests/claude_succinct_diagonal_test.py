# SPDX-License-Identifier: Apache-2.0
# Exact finite checks of selector agreement and distributed description retrieval.
# Not a test of the asymptotic theorem or the full Claude universal evaluator.
from itertools import product
from random import Random
from fractions import Fraction

def swap(q,i,j):
    return q ^ (((q>>i ^ q>>j)&1)*((1<<i)|(1<<j)))

def route_map(q,i,k):
    if i&1: q=swap(q,0,k)
    if i&2 and k>=2: q=swap(q,1,k)
    return q

def routed_columns(x,i,k):
    # Pull back by B = second_swap o first_swap, in reverse order.
    a=x[:]
    if i&2 and k>=2: a=[a[swap(q,1,k)] for q in range(len(x))]
    if i&1: a=[a[swap(q,0,k)] for q in range(len(x))]
    return a

def params(i,k,seed):
    # An explicit short descriptor: row, fixed neighbour offset, sign mode, scale.
    return ((i+seed)%5, ((i>>2)^seed)% (1<<k), (i>>1)&1, 1+(i+seed)%3)

def gen_block(i,q,k,seed):
    # The generator emits the assigned slice of the descriptor, not the whole list.
    j=q&((1<<k)-1); kap=q>>k
    p=params(i,k,seed)
    return tuple((t,v) for t,v in enumerate(p) if t%(1<<k)==j and kap==0)

def cnt(p,cols,k,tau):
    row,delta,mode,scale=p
    if scale!=tau: return 0
    z=0
    for y in range(1<<(1<<k)):
        w=1
        for a in range(1<<k):
            v=(y>>a)&1; u=(y>>(a^delta))&1; b=cols[a][row]
            # Keep or reject according to an input-dependent local test.
            if (v^u)!= (b if mode else 0): w=0; break
            if v^b: w=-w
        z+=w
    return z

def main():
    rng=Random(20261224)
    agreements=routes=blocks=coeffs=diags=0
    for K in (1,2):
        Q=1<<K; good=0
        for fields in product(range(4),repeat=Q):
            passed=all(fields[q]==fields[q^(1<<j)] for q in range(Q) for j in range(K))
            assert passed==(len(set(fields))==1)
            agreements+=1; good+=passed
        assert good==4
    negative=positive=zero=0
    for k in (1,2,3):
        Q=1<<(k+1); A=1<<k
        for _ in range(20):
            seed=rng.randrange(16)
            # The first columns may contain encoding data; the equality must use the SAME x.
            x=[tuple(rng.randrange(2) for _ in range(5)) for _ in range(Q)]
            x[0]=tuple((seed>>j)&1 for j in range(5))
            direct=[int(t==1) for t in (1,2,3)]
            compiled=direct[:]
            for i in range(16):
                b=routed_columns(x,i,k)
                assert b==[x[route_map(q,i,k)] for q in range(Q)]
                routes+=1
                parts=[gen_block(i,q,k,seed) for q in range(Q)]
                for a in range(A):
                    # At site a, gather at fixed XOR offsets and index by absolute a^offset.
                    fields=[None]*4
                    for off in range(A):
                        for t,v in parts[a^off]:
                            assert fields[t] is None
                            fields[t]=v
                    assert tuple(fields)==params(i,k,seed)
                    blocks+=1
                for t in (1,2,3):
                    v=cnt(params(i,k,seed),[x[route_map(a,i,k)] for a in range(A)],k,t)
                    w=cnt(tuple(fields),b[:A],k,t)
                    assert v==w
                    direct[t-1]+=v; compiled[t-1]+=w; coeffs+=1
                    negative+=v<0; positive+=v>0; zero+=v==0
            assert compiled==direct
            diff=sum(Fraction(compiled[t-1]-(direct[t-1]-int(t==1)),2**t) for t in (1,2,3))
            assert diff==Fraction(1,2)
            diags+=1
    # Distinct signed character functions: distinguish any pair by one set bit.
    chars=0
    for h in range(1,9):
        for i in range(1<<h):
            for j in range(i):
                t=((i^j)&-(i^j)).bit_length()-1
                assert ((i>>t)&1)!=((j>>t)&1)
                chars+=1
    print(dict(selector_checks=agreements,routes=routes,block_checks=blocks,coefficient_checks=coeffs,diagonal_checks=diags,negative=negative,positive=positive,zero=zero,distinct_character_pairs=chars))
if __name__=='__main__': main()
