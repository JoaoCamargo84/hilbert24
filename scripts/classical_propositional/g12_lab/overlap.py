"""Can an early active port be retained while resolving the other roots?"""
from collections import Counter
import random

import bis
import fast as F
import gen2
from keep2 import at
from rigid import project
from switches import supports


def study(s,e,st):
    E=F.keep(s,[i for i,v in enumerate(e) if v])
    assert len(F.alive(E))==E.n
    for z in E.cuts:
        if not F.lit(E.seq[z][1]) or not at(E,range(E.n),z,0): continue
        st['active']+=1
        for d in E.cuts:
            if z==d: continue
            st['other root']+=1
            if not any(at(T,F.alive(T),z,0) for T in (project(E,d,q) for q in (0,1))):
                st['neither']+=1
                if st['neither']==1: print('neither',z,d,E.seq,E.loc[:24],flush=True)
        cases=supports(E,set(range(E.n)),z)
        if all(a for a,b,H,G in cases): st['bypass everywhere']+=1
        if not any(H[2] and G[2] for a,b,H,G in cases):
            st['no overlap']+=1
            if st['no overlap']==1: print('no overlap',z,E.seq,E.loc[:24],flush=True)


def check(draws=1050):
    rng=random.Random(12556)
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
            if F.size(s,m)>1400:
                st['cap']+=1
                break
            s,e=bis.lstep(s,e,m)
            s,e=bis.quotient(s,bis.early(s,e))
    print(dict(st))


if __name__=='__main__':
    check()
