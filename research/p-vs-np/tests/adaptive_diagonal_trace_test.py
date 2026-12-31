# SPDX-License-Identifier: Apache-2.0
# Exact miniature test of the unique-trace diagonal generator.
from itertools import product
from random import Random
from time import perf_counter
R,K,H,G,W=10,2,2,6,3
A=R+K; D=1<<R; I=4  # 2 constants + H+K inputs + G gates <= 16
B=2+H+K
P=G*(2+A*I)+W*I
L=2; BS=1<<(((P+(1<<L)-1)//(1<<L)-1).bit_length()); PP=BS*(1<<L)
assert BS+K<D and P<=PP
bits=lambda x,n: tuple((x>>j)&1 for j in range(n))
num=lambda a: sum(v<<j for j,v in enumerate(a))
# ops: 0=AND, 1=XOR, 2=NOT, 3=READ_X

def encode(prog,outs):
    p=tuple(v for op,refs in prog for v in bits(op,2)+tuple(x for a in refs for x in bits(a,I)))+tuple(v for a in outs for v in bits(a,I))
    assert len(p)==P
    return p+(0,)*(PP-P)

def decode(p):
    j=0; prog=[]
    for t in range(G):
        op=num(p[j:j+2]);j+=2
        refs=[]
        for _ in range(A):
            refs.append(num(p[j:j+I]));j+=I
        prog.append((op,tuple(refs)))
    outs=[]
    for _ in range(W):
        outs.append(num(p[j:j+I]));j+=I
    return prog,outs

def xbit(p,r,c):
    return p[(c&((1<<L)-1))*BS+r] if r<BS else ((c>>(r-BS))&1 if r<BS+K else 0)

def gather(full,q,reorder=True):
    a=[tuple(full[r][q^u] for r in range(BS)) for u in range(1<<L)]
    if reorder:
        for j in range(L):
            if (q>>j)&1:a=[a[u^(1<<j)] for u in range(1<<L)]
    return tuple(v for block in a for v in block)

def base(i,q): return (0,1)+bits(i,H)+bits(q,K)

def run(prog,outs,i,q,full):
    vals=list(base(i,q)); args=[]
    for op,refs in prog:
        a=tuple(vals[r] for r in refs);args.append(a)
        z=(a[0]&a[1] if op==0 else a[0]^a[1] if op==1 else 1-a[0] if op==2 else full[num(a[:R])][num(a[R:])])
        vals.append(z)
    return tuple(vals[B:]),tuple(args),tuple(vals[r] for r in outs)

# Fixed Batcher bitonic network; no data-dependent comparison schedule.
def bitonic(records):
    n=1
    while n<len(records): n*=2
    a=list(records)+[(9,0,0,0)]*(n-len(records)); k=2
    while k<=n:
        j=k//2
        while j:
            for i in range(n):
                b=i^j
                if b>i and ((a[i]>a[b]) == ((i&k)==0)):
                    a[i],a[b]=a[b],a[i]
            j//=2
        k*=2
    return a[:len(records)]

# records = (namespace, index, 0=source/1=query, bit).
# Sorted consecutive records with same key must agree.
def verify(p,i,q,trace):
    prog,outs=decode(p);z,args,out=trace
    if len(z)!=G or len(args)!=G or len(out)!=W:return False
    vals=base(i,q)+z
    rec=[(0,j,0,v) for j,v in enumerate(vals)]+[(1,j,0,v) for j,v in enumerate(p)]
    for t,((op,refs),a) in enumerate(zip(prog,args)):
        if len(a)!=A or any(r>=B+t for r in refs):return False
        rec.extend((0,r,1,v) for r,v in zip(refs,a))
        if op==3:
            r,c=num(a[:R]),num(a[R:])
            if r<BS:rec.append((1,(c&((1<<L)-1))*BS+r,1,z[t]))
            elif z[t] != (bits(c,K)[r-BS] if r<BS+K else 0):return False
        elif z[t] != (a[0]&a[1] if op==0 else a[0]^a[1] if op==1 else 1-a[0]):return False
    if any(r>=len(vals) for r in outs):return False
    rec.extend((0,r,1,v) for r,v in zip(outs,out))
    last=None
    for ns,key,tag,v in bitonic(rec):
        if last is None or last[:2]!=(ns,key):
            if tag!=0:return False
        elif tag==0 or last[3]!=v:return False
        last=(ns,key,tag,v)
    return True

def refs_at(row,col):return bits(row,R)+bits(col,K)

def read(row,col):return (3,refs_at(row,col))

def gate(op,a=0,b=0):return (op,(a,b)+(0,)*(A-2))

def fixed_program():
    # First read a coordinate from another column. Use this answer as the
    # low address bit of the next query into our own program encoding.
    a=read(BS,1)
    b=(3,(B,)+(0,)*(R-1)+bits(2,K))
    c=read(BS+1,2)
    d=read(BS+K,3)
    e=gate(1,B+1,B+2)
    f=gate(0,B+4,B)
    return [a,b,c,d,e,f],[B+1,B+4,B+5]

def random_program(rng):
    prog=[]
    for t in range(G):
        op=rng.randrange(4)
        if op==3:
            row=rng.choice([rng.randrange(BS),BS+rng.randrange(K),rng.randrange(BS+K,D)])
            ref=list(refs_at(row,rng.randrange(1<<K)))
            for _ in range(rng.randrange(4)):
                ref[rng.randrange(A)]=rng.randrange(B+t)
            prog.append((op,tuple(ref)))
        else:prog.append(gate(op,rng.randrange(B+t),rng.randrange(B+t)))
    return prog,[rng.randrange(B+G) for _ in range(W)]

def main():
    start=perf_counter(); rng=Random(202612312227)
    ok=bad=exhaust=0; categories=set(); signs=set(); diagonal=0; misordered=0; gathers=0
    for j in range(25):
        prog,outs=fixed_program() if j==0 else random_program(rng)
        p=encode(prog,outs);assert decode(p)==(prog,outs)
        full=tuple(tuple(xbit(p,r,c) for c in range(1<<K)) for r in range(D))
        for q in range(1<<K):
            assert gather(full,q)==p; gathers+=1
            misordered+=int(gather(full,q,False)!=p)
        for i,q in product(range(1<<H),range(1<<K)):
            local=gather(full,q)
            tr=run(prog,outs,i,q,full); assert verify(local,i,q,tr);ok+=1
            z,args,out=tr
            for (op,_),a in zip(prog,args):
                if op==3:
                    r=num(a[:R]);categories.add('code' if r<BS else 'coord' if r<BS+K else 'zero')
            # Flip a random operand, output, or gate bit; each is forced.
            for kind in range(3):
                if kind==0:
                    t=rng.randrange(G);b=rng.randrange(A);aa=[list(a) for a in args];aa[t][b]^=1
                    wrong=(z,tuple(map(tuple,aa)),out)
                elif kind==1:
                    oo=list(out);oo[rng.randrange(W)]^=1;wrong=(z,args,tuple(oo))
                else:
                    zz=list(z);zz[rng.randrange(G)]^=1;wrong=(tuple(zz),args,out)
                assert not verify(local,i,q,wrong);bad+=1
            if j<3:
                survivors=[]
                for zz in product((0,1),repeat=G):
                    vals=base(i,q)+zz
                    aa=tuple(tuple(vals[r] for r in refs) for _,refs in prog)
                    oo=tuple(vals[r] for r in outs)
                    if verify(local,i,q,(zz,aa,oo)):survivors.append(zz)
                    exhaust+=1
                assert survivors==[z]
        # Miniature signed evaluator of adaptive descriptions. Every output
        # bit selects one of 2^W local signed factors, no global sum evaluated
        # by the verifier. Check exact coefficient and +1 offset separately.
        for tau in (1,2,3):
            total=0;ref_total=0
            for i in range(1<<H):
                val=ref_val=1
                for q in range(1<<K):
                    tr=run(prog,outs,i,q,full);out=tr[2]
                    factor=(1,-1,0,1,1,-1,0,-1)[num(out)^tau]
                    val*=factor if verify(gather(full,q),i,q,tr) else 0
                    ref_val*=factor
                total+=val;ref_total+=ref_val;signs.add(ref_val)
            assert total+(tau==1)==ref_total+(tau==1);diagonal+=1
    print(f'valid={ok}, altered={bad}, exhaustive_candidates={exhaust}, coefficient_checks={diagonal}, read_categories={sorted(categories)}, signs={sorted(signs)}, gathers={gathers}, misordered={misordered}, time={perf_counter()-start:.3f}s')

if __name__=='__main__':main()
