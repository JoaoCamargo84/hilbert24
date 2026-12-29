"""Must a projection to either branch still have a lifting port?"""
from collections import Counter
import random

import bis
import fast as F
import gen2
from keep2 import at
from rigid import project


def study(s,e,st):
    E=F.keep(s,[i for i,flag in enumerate(e) if flag])
    assert len(F.alive(E))==E.n
    for z in E.cuts:
        if not at(E,range(E.n),z,0): continue
        lit=F.lit(E.seq[z][1])
        for q in (0,1):
            T=project(E,z,q)
            K=F.alive(T)
            st['literal' if lit else 'compound']+=1
            if not any(r==z for i in K for r,p in T.loc[2*i:2*i+2]):
                st['failure',lit]+=1
                if st['failure',lit]<=2:
                    print('failure',lit,E.cuts,z,q,E.seq,E.loc[:32],flush=True)


def check(draws=1300):
    rng=random.Random(12554)
    st=Counter()
    for _ in range(draws):
        n=rng.randrange(2,7)
        A=gen2.formula(rng,n)
        lab={i:rng.choice((1,-1,2,-2,3,10+i)) for i in range(n)}
        s=gen2.sample(rng,A,lab,rng.choice((.5,1)),rng.choice((.5,1)))
        if s is None or s.n>40: continue
        st['inputs']+=1
        e=bis.early(s,[True]*s.n)
        while s.cuts:
            study(s,e,st)
            m=rng.choice(F.moves(s))
            if F.size(s,m)>1800:
                st['cap']+=1
                break
            s,e=bis.lstep(s,e,m)
            s,e=bis.quotient(s,bis.early(s,e))
    print(dict(st))


if __name__=='__main__':
    check()
