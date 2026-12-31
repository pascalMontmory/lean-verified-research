# SPDX-License-Identifier: Apache-2.0
from itertools import product, combinations
from math import comb, factorial
from hashlib import sha256


def sgn(x):
    return (x > 0) - (x < 0)


def preorder_tree(k):
    n = 1 << k
    children = [[] for _ in range(n)]
    for r in range(1, n):
        children[r ^ (1 << (r.bit_length()-1))].append(r)
    order = []
    def walk(r):
        order.append(r)
        for c in children[r]:
            walk(c)
    walk(0)
    return children, order


def compare_tree(x, y, anchor, children):
    def walk(r):
        c = sgn(((x >> (r ^ anchor)) & 1) - ((y >> (r ^ anchor)) & 1))
        for v in children[r]:
            d = walk(v)
            if not c:
                c = d
        return c
    return walk(0)


def key(x, anchor, order):
    return tuple((x >> (r ^ anchor)) & 1 for r in order)


def check_orders():
    comparisons = 0
    for k in range(4):
        n = 1 << k
        children, order = preorder_tree(k)
        for a in range(n):
            keys = [key(x, a, order) for x in range(1 << n)]
            for x, y in product(range(1 << n), repeat=2):
                assert compare_tree(x,y,a,children) == sgn((keys[x]>keys[y])-(keys[x]<keys[y]))
                comparisons += 1
    return comparisons


def signed_count(table, data, k):
    n = 1 << k
    ans = []
    for x in range(1 << n):
        z = 1
        for a in range(n):
            u = (x >> a) & 1
            v = (x >> (a ^ (1 if k else 0))) & 1
            # Translation-invariant local factor with one public input bit.
            z *= table[2*u+v] * (-1 if ((data >> a)&1) and u else 1)
        ans.append(z)
    return ans


def check_lifts():
    configs = residues = tuples = normalization = 0
    for k in (0,1,2):
        n = 1 << k
        children, order = preorder_tree(k)
        for table in product((-1,0,1), repeat=4):
            for data in range(1 << n):
                signs = signed_count(table,data,k)
                valid = [i for i,v in enumerate(signs) if v]
                P = len(valid); A = sum(signs); B = signs.count(-1); W = P % 2
                configs += 1
                # Explicit counts of ordered lists for every possible anchor.
                max_j = 4
                totals = [0]*(max_j+1)
                for a in range(n):
                    ordered = sorted(valid,key=lambda x:key(x,a,order))
                    for j in range(1,max_j+1):
                        count=0
                        for seq in combinations(ordered,j):
                            assert all(compare_tree(x,y,a,children)<0 for x,y in zip(seq,seq[1:]))
                            count+=1
                        assert count==comb(P,j)
                        totals[j]+=count
                        tuples+=count
                for b in range(1,max_j+1):
                    z=A+(2*B if b>=2 else 0)+sum((-2)**(j-1)*comb(P,j) for j in range(2,b+1))
                    assert (z-W)%(1<<b)==0
                    residues+=1
                    # Raw integer numerator including the anchor factor N.
                    raw=n*A+(2*n*B if b>=2 else 0)+sum((-2)**(j-1)*totals[j] for j in range(2,b+1))
                    assert raw==n*z and (raw-n*W)%(n*(1<<b))==0
                    normalization+=1
    return configs,residues,tuples,normalization


def check_optimality():
    count=0
    for b in range(1,33):
        # b-th finite difference of parity on 0,...,b.
        z=sum((-1)**(b-i)*comb(b,i)*(i%2) for i in range(b+1))
        assert z==(-2)**(b-1) and z%(1<<b)
        for j in range(b):
            assert sum((-1)**(b-i)*comb(b,i)*comb(i,j) for i in range(b+1))==0
            count+=1
    return count

def check_power_tradeoff():
    nchecks = 0
    for b in range(1,33):
        mod = 1 << b
        c = [0]*(b+1)
        falling = [1]
        for j in range(1,b+1):
            prev = falling
            falling = [0]*(j+1)
            for i,a in enumerate(prev):
                falling[i] -= (j-1)*a
                falling[i+1] += a
            v = j-j.bit_count()
            u = factorial(j) >> v
            mult = ((-1)**(j-1) * (1 << (j-1-v)) * pow(u,-1,mod))%mod
            for i,a in enumerate(falling):
                c[i] = (c[i]+mult*a)%mod
        for x in range(512):
            assert sum(a*pow(x,i,mod) for i,a in enumerate(c))%mod == x%2
            nchecks += 1
        if b>=2:
            assert any(a%2 for a in c[2:])
    return nchecks


def check_flag_uniqueness():
    children,order = preorder_tree(2)
    n = len(order)
    total=0
    for x,y in product(range(1<<n),repeat=2):
        for anchor in range(n):
            ok=0; lt=0
            for flags in product((-1,0,1,2),repeat=n):
                if 2 in flags:
                    continue
                for r in range(n):
                    val=sgn(((x>>(r^anchor))&1)-((y>>(r^anchor))&1))
                    for c in children[r]:
                        if not val:
                            val=flags[c]
                    if val!=flags[r]:
                        break
                else:
                    ok+=1
                    lt+=flags[0]<0
                total+=1
            assert ok==1 and lt==(compare_tree(x,y,anchor,children)<0)
    return total

if __name__=='__main__':
    print('tree comparisons',check_orders())
    print('configs, residues, ordered tuples, normalized residues',check_lifts())
    print('finite-difference checks',check_optimality())
    print('power polynomial checks',check_power_tradeoff())
    print('valid-code flag assignments checked',check_flag_uniqueness())
    print('sha256',sha256(open(__file__,'rb').read()).hexdigest())
