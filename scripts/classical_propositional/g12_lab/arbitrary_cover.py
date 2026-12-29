"""Test every-clause propagation on arbitrary colours, with a fixed projection check."""
from collections import Counter
import random
import bis, fast as F, gen2
from every_clause import resolved

def study(s,rng,st):
    R=[set(D) for cs,D in resolved(s)]
    if not R or not all(R):return
    # A transversal, independent of the actual early flags.
    red={rng.choice(sorted(d)) for d in R}
    e=[i not in red for i in range(s.n)]
    assert all(D & red for D in R)
    for m in F.moves(s):
        z,q=m
        if F.size(s,m)>500:continue
        t,h=bis.lstep(s,e,m)
        for cs,D in resolved(t):
            assert any(not h[i] for i in D)
            st['clause',q]+=1
        st['move',q]+=1

def check():
    rng=random.Random(12570);st=Counter()
    for _ in range(260):
        n=rng.randrange(2,6)
        A=gen2.formula(rng,n)
        lab={i:rng.choice((1,-1,2,-2,3,10+i)) for i in range(n)}
        s=gen2.sample(rng,A,lab,rng.choice((.65,1)),rng.choice((.65,1)))
        if s is None or s.n>30:continue
        st['inputs']+=1
        while s.cuts:
            study(s,rng,st)
            m=rng.choice(F.moves(s))
            if F.size(s,m)>500:break
            t=F.step(s,m)
            s,_=bis.quotient(t,[True]*t.n)
    print(st)

if __name__=='__main__':check()
