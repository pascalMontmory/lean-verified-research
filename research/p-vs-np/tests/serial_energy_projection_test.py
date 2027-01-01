"""Exact signed CAR chain vs Boolean circuit enumeration. Python standard library."""
from collections import defaultdict
from itertools import product
import random


def apply(v, terms):
    # terms: (mode, creation?), coefficient +1; CAR signs in ordered Fock basis.
    out = defaultdict(int)
    for mask, coeff in v.items():
        for i, create in terms:
            if bool(mask & (1 << i)) == create:
                continue
            sign = (-1)**((mask & ((1 << i)-1)).bit_count() % 2)
            out[mask ^ (1 << i)] += coeff*sign
    return {m:c for m,c in out.items() if c}


def energy(m):
    return sum(2*i+1 for i in range(m.bit_length()) if m >> i & 1)


def proj(v, e):
    return {m:c for m,c in v.items() if energy(m)==e}


def toggle(v,i):
    return apply(v, [(i,True),(i,False)])


def conjugated(v, e, modes):
    for i in modes:
        v = toggle(v,i)
    v = proj(v,e)
    for i in reversed(modes):
        v = toggle(v,i)
    return v


def code(x):
    return sum(((0b1001,0b0110)[a]) << (4*j) for j,a in enumerate(x))


def init(r):
    # r data registers, one fixed anchor (bit 0). Every projection uses E.
    v={0:1}; E=8*(r+1)**2
    for j in range(r+1):
        a=4*j
        v=apply(v,[(a+3,True)])
        v=apply(v,[(a,True)])
    assert v=={code((0,)*(r+1)):1}
    for j in range(r):
        a=4*j
        v=apply(v,[(a,False)])
        v=apply(v,[(a+3,False)])
        v=apply(v,[(a+2,True),(a+3,True)])
        v=apply(v,[(a,True),(a+1,True)])
        v=proj(v,E)
    assert v=={code(x+(0,)):1 for x in product(range(2),repeat=r)}
    return v,E


def modes(j, kind):
    a=4*j
    return tuple(a+i for i in {'+1':(0,1),'+2':(0,2),'-1':(2,3),'-2':(1,3)}[kind])


def AND(v,E,x,y,z,t,anchor):
    return conjugated(v,E,modes(x,'+1')+modes(y,'+1')+modes(z,'-2')+modes(t,'-1')+modes(anchor,'+1'))


def NOT(v,E,x,z):
    return conjugated(v,E,modes(x,'+1')+modes(z,'+1'))


def pin1(v,E,x,anchor):
    return conjugated(v,E,modes(x,'+1')+modes(anchor,'+1'))


def readout(v,r):
    for j in reversed(range(r)):
        a=4*j
        v=apply(v,[(a,False),(a+1,False)])
        v=apply(v,[(a+2,False),(a+3,False)])
    assert set(v)<= {0}
    return v.get(0,0)


def local_checks():
    v,E=init(4)
    assert AND(v,E,0,1,2,3,4)=={code(x+(0,)):1 for x in product(range(2),repeat=4) if x[0]+x[1]==2*x[2]+x[3]}
    assert NOT(v,E,0,1)=={code(x+(0,)):1 for x in product(range(2),repeat=4) if x[0]+x[1]==1}
    assert pin1(v,E,0,4)=={code(x+(0,)):1 for x in product(range(2),repeat=4) if x[0]==1}
    # Omitting the per-register initialization filters allows opposite energy errors to cancel.
    v={0:1}
    for j in range(2):
        a=4*j
        v=apply(v,[(a+2,True),(a+3,True)])
        v=apply(v,[(a,True),(a+1,True)])
    v=proj(v,32)
    assert len(v)==6 and len(init(2)[0])==4
    # Omitting inverse toggles corrupts the code; no valid readout of this gate.
    v,E=init(4)
    for i in modes(0,'+1')+modes(1,'+1')+modes(2,'-2')+modes(3,'-1')+modes(4,'+1'):
        v=toggle(v,i)
    v=proj(v,E)
    assert not(set(v)&set(init(4)[0]))
    return 16+16+16


def check_circuit(n,gates):
    # Gate indices refer to logical registers; AND adds an extra XOR witness register.
    r=n+len(gates)+sum(g[0]=='and' for g in gates)
    v,E=init(r); extras=n+len(gates)
    for j,g in enumerate(gates):
        z=n+j
        if g[0]=='not': v=NOT(v,E,g[1],z)
        else:
            v=AND(v,E,g[1],g[2],z,extras,r);extras+=1
    v=pin1(v,E,n+len(gates)-1,r)
    expected=[]
    for x in product(range(2),repeat=n):
        a=list(x);t=[]
        for g in gates:
            if g[0]=='not': a.append(1-a[g[1]])
            else:
                t.append(a[g[1]]^a[g[2]])
                a.append(a[g[1]]&a[g[2]])
        if a[-1]: expected.append(tuple(a+t))
    assert v=={code(x+(0,)):1 for x in expected}
    assert readout(v,r+1)==len(expected)
    for p in (1,2,3,8): assert readout(v,r+1)%(1<<p)==len(expected)%(1<<p)
    return 1<<r,len(expected)


if __name__=='__main__':
    print('local boundary entries:',local_checks())
    rng=random.Random(20270101); instances=traces=solutions=0
    for n in (2,3):
        for gcount in (1,2,3,4):
            for _ in range(20):
                gates=[]
                for j in range(gcount):
                    if rng.randrange(2): gates.append(('not',rng.randrange(n+j)))
                    else: gates.append(('and',*rng.sample(range(n+j),2)))
                a,b=check_circuit(n,gates);instances+=1;traces+=a;solutions+=b
    print('circuits:',instances,'encoded assignments:',traces,'accepted:',solutions,'modular comparisons:',4*instances)
    print('all assertions passed')
