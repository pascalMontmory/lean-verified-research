# SPDX-License-Identifier: Apache-2.0
from itertools import product
from random import Random


def fwht(v):
    a = list(v)
    k = 1
    while k < len(a):
        for i in range(0, len(a), 2*k):
            for j in range(i, i+k):
                x, y = a[j], a[j+k]
                a[j], a[j+k] = x+y, x-y
        k *= 2
    return a


def sharp():
    count = 0
    for q in range(1, 9):
        N = 1 << q
        # Encoded schedule A_h: query i contains preceding answer bit.
        # h is the q-1 bit prefix; its two completions have indices 2h,2h+1.
        for lam in (1, 3, 7):
            D = N*(1 << (lam+1))
            theta = D >> lam
            Zpos = Zsigned = 0
            for h in range(N//2):
                pos = [0]*N
                pos[0] = D-theta
                pos[2*h+1] += theta
                sig = [theta//N]*N
                sig[0] += D-theta
                sig[2*h] -= theta//2
                sig[2*h+1] += theta//2
                assert sum(pos) == sum(sig) == D
                assert min(pos) >= 0
                assert sum(abs(pos[i]-(D if i==0 else 0)) for i in range(N)) == 2*theta
                assert sum(abs(sig[i]-(D if i==0 else 0)) for i in range(N)) <= 3*theta
                for v in (pos,sig):
                    F = fwht(v)
                    assert F[0] == D and all(D-2*theta <= a <= D for a in F)
                    assert fwht(F) == [N*a for a in v]
                    count += N
                for j in range(q):
                    block = 1 << (q-j)
                    marg = [sum(sig[i:i+block]) for i in range(0,N,block)]
                    expected = [theta//(1<<j)]*(1<<j)
                    expected[0] += D-theta
                    assert marg == expected
                    count += len(marg)
                Zpos += (-1 if h==0 else 1)*pos[2*h] + pos[2*h+1]
                Zsigned += -sig[2*h] + sig[2*h+1]
            assert Zpos + D == Zsigned + D == (N//2+1)*theta
            count += 2
    return count


def schedule(policy, y, q):
    return tuple(policy[j][y >> (q-j)] for j in range(q))


def random_checks():
    rng = Random(20261230)
    causal = witness = defect = 0
    for q in range(1, 7):
        N = 1 << q
        for _ in range(40):
            policy = [[rng.randrange(3) for h in range(1<<j)] for j in range(q)]
            truth = [rng.randrange(2) for _ in range(3)]
            tables = [truth]+[[rng.randrange(2) for _ in range(3)] for i in range(5)]
            weights = [27,1,1,1,1,1]
            def answer(A,T):
                v=0
                for a in A: v=2*v+T[a]
                return v
            def law(A):
                p=[0]*N
                for T,w in zip(tables,weights): p[answer(A,T)]+=w
                return p
            As=[schedule(policy,y,q) for y in range(N)]
            true=[y for y,A in enumerate(As) if answer(A,truth)==y]
            assert len(true)==1
            star=true[0]
            mass=[law(A)[y] for y,A in enumerate(As)]
            assert sum(mass)==32 and mass[star]>=27
            signs=[rng.choice((-1,0,1)) for y in range(N)]
            assert abs(sum(s*m for s,m in zip(signs,mass))-32*signs[star])<=10
            causal += N
            # Positive offline laws, no prefix consistency assumed; each
            # is within 5/32 TV of its exact answer.
            laws={}
            for A in set(As):
                p=[0]*N
                p[answer(A,truth)]=27
                for i in range(5): p[rng.randrange(N)]+=1
                laws[A]=p
            mass=[laws[A][y] for y,A in enumerate(As)]
            assert sum(mass[y] for y in range(N) if y!=star) <= (N//2)*5
            assert abs(sum(s*m for s,m in zip(signs,mass))-32*signs[star]) <= (N//2+1)*5
            def cylinder(j,h):
                i=h<<(q-j)
                return sum(laws[As[i]][i:i+(1<<(q-j))])
            ds=[cylinder(j+1,2*h)+cylinder(j+1,2*h+1)-cylinder(j,h)
                for j in range(q) for h in range(1<<j)]
            assert sum(mass)==32+sum(ds)
            assert abs(sum(s*m for s,m in zip(signs,mass))-32*signs[star]) <= 10+sum(map(abs,ds))
            defect += N
            # Necessity: switch suffix only after one prefix h. The
            # trace mass changes by the difference in its marginal.
            for j in range(1,q):
                h=rng.randrange(1<<j); A=tuple(rng.randrange(3) for _ in range(q))
                B=A[:j]+tuple(rng.randrange(3) for _ in range(q-j))
                p=[0]*N; r=[0]*N
                for i in range(32): p[rng.randrange(N)]+=1; r[rng.randrange(N)]+=1
                if A==B: r=p
                I=range(h<<(q-j),(h+1)<<(q-j))
                assert sum(r[y] if y in I else p[y] for y in range(N)) == 32+sum(r[y]-p[y] for y in I)
                witness += 1
    return causal, defect, witness


if __name__ == '__main__':
    print('sharp Walsh/prefix checks:',sharp())
    c,d,w=random_checks()
    print('coherent seed leaf checks:',c)
    print('noncausal defect leaf checks:',d)
    print('suffix-switch checks:',w)
