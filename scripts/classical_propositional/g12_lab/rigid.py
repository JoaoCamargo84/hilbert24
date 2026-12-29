"""Test the two projection properties used at the first split."""
import random
from collections import Counter

import fast as F
import gen2
from keep2 import at


def project(s,z,b):
    t=F.keep(s,F.side(s,z,b))
    t.seq=dict(t.seq)
    t.seq[z]=s.seq[z][1+b]
    t.loc=[(r,p[1:] if r==z else p) for r,p in t.loc]
    return t


def check():
    rng=random.Random(12535)
    st=Counter()
    for _ in range(600):
        n=rng.randrange(2,7)
        A=gen2.formula(rng,n)
        L={i:rng.choice((1,-1,2,-2,3,10+i)) for i in range(n)}
        s=gen2.sample(rng,A,L,rng.choice((.5,1)),rng.choice((.5,1)))
        if s is None or s.n>40:
            continue
        z,=s.cuts
        for q in range(2):
            t=project(s,z,q)
            assert F.alive(t)
            for i in range(t.n):
                if any(r==z for r,p in t.loc[2*i:2*i+2]):
                    assert not F.alive(F.keep(t,[j for j in range(t.n) if j!=i]))
                    st['forced']+=1
            if t.seq[z][0]=='&':
                for b in range(2):
                    v=project(t,z,b)
                    assert F.alive(v)
                    assert not F.alive(F.keep(v,[i for i in range(v.n)
                                          if all(r!=z for r,p in v.loc[2*i:2*i+2])]))
                    st['conjuncts']+=1
            else:
                for b in range(2):
                    if at(t,range(t.n),z,b):
                        assert not F.alive(F.keep(t,F.side(t,z,1-b)))
                        st['disjuncts']+=1
    print(dict(st))


if __name__ == '__main__':
    check()
