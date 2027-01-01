"""Exact finite tests for local dual-rail energy sectors (Python 3)."""
from itertools import product
import random

# Each pair contains exactly one occupied mode. Reversed pairs contribute
# negative slope in the logical bit. Mode i has weight 2*i+1.
COPY = ((0,1),(2,3),(6,4))
AND = ((0,1),(2,3),(6,4),(8,7))

def energy(pairs, bits):
    return sum(2*p[b]+1 for p,b in zip(pairs,bits))

def sector(pairs,bits):
    return int(energy(pairs,bits)==energy(pairs,(0,)*len(pairs)))

local = 0
for a,b,c in product(range(2),repeat=3):
    assert sector(COPY,(a,b,c)) == int(a==b==c)
    local += 1
    for d in range(2):
        assert sector(AND,(a,b,c,d)) == int(a+b==2*c+d)
        local += 1
    assert sum(sector(AND,(a,b,c,d)) for d in range(2)) == int(c==(a&b))

# COPY projected signature fails a necessary Pfaffian identity at its
# nonzero basis point: shift by the all-zero logical dual-rail state.
# On six ports it has support empty and full, hence every 2-port
# coefficient is zero but the 6-port coefficient equals one.
def copy_shifted(mask):
    occ = mask ^ 0b010101
    bits=[]
    for i in range(3):
        pair=(occ>>(2*i))&3
        if pair not in (1,2): return 0
        bits.append(int(pair==2))
    return sector(COPY,bits)
assert copy_shifted(0)==copy_shifted(63)==1
assert all(copy_shifted(m)==0 for m in range(64) if m.bit_count()==2)

rng=random.Random(270101)
circuits=traces=accepted=0
for n in range(1,5):
    for g in range(1,6):
        for trial in range(20):
            gates=[(rng.randrange(n+i),rng.randrange(n+i),rng.randrange(2),rng.randrange(2)) for i in range(g)]
            expected=actual=0
            # Independent forward circuit evaluation with complemented edges.
            for x in product(range(2),repeat=n):
                values=list(x)
                for a,b,na,nb in gates: values.append((values[a]^na)&(values[b]^nb))
                expected+=values[-1]
            # Enumerate candidate traces; the local energy slack is summed exactly.
            for values in product(range(2),repeat=n+g):
                if not values[-1]: continue
                count=1
                for i,(a,b,na,nb) in enumerate(gates):
                    count*=sum(sector(AND,(values[a]^na,values[b]^nb,values[n+i],t)) for t in (0,1))
                actual+=count
                traces+=1
            assert actual==expected
            circuits+=1
            accepted+=actual
print(f'local={local}, circuits={circuits}, traces={traces}, accepted={accepted}; all assertions passed')
