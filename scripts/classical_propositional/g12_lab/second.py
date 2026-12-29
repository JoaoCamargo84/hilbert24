"""At a second reduction inspect the untouched child of the first cut.

Test the side whose parent was a conjunction. There should be a free
lifting part at the sibling, independent of the hub, in a layer where
links from the opposite side have lost every possible support.
"""
from collections import Counter
import random
import gen2
import fast as F
from keep2 import at
from split import freehub


def inspect(st, orig):
    a, = orig.cuts
    disj = int(orig.seq[a][1][0]=='&')
    y = 1-disj
    s = F.compound(orig,a)
    P = set(F.alive(s,cutsfree=s.cuts))
    E = set(F.alive(s))
    for d in s.cuts:
        assert at(s,P,d,y)
    for c,q in F.moves(s):
        d, = [r for r in s.cuts if r!=c]
        if not at(s,P,c,disj):
            assert P > E
            st['missing first side'] += 1
            continue
        R = freehub(s,F.side(s,c,y))
        assert at(s,R,d,y) and not at(s,R,d,disj)
        if F.size(s,(c,q))>1800:
            st['cap']+=1
            continue
        t = F.step(s,(c,q))
        live = set(F.alive(t))
        free = set(F.alive(t,cutsfree=t.cuts))
        assert free>live
        # Isolate a lifting part on the sibling, outside the entire late hub.
        W = freehub(t,[i for i in free-live if all(
            r not in t.cuts or (r==d and p[0]==y) for r,p in t.loc[2*i:2*i+2])])
        assert at(t,W,d,y)
        st['compound' if q is None else 'disjunction host' if q==disj else 'conjunction host']+=1


def check():
    rng = random.Random(12533)
    st = Counter()
    for _ in range(1200):
        n = rng.randrange(2,7)
        A = gen2.formula(rng,n)
        L = {i:rng.choice((1,-1,2,-2,3,10+i)) for i in range(n)}
        s = gen2.sample(rng,A,L,rng.choice((.5,1)),rng.choice((.5,1)))
        if s is None or s.n>40:
            continue
        st['inputs'] += 1
        inspect(st,s)
    print(dict(st))


if __name__ == '__main__':
    check()
