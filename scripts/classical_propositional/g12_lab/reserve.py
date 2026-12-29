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


def outside(s, c):
    # The active root is completely unconstrained, including internal nodes.
    # Use a fresh literal root for each token there.
    seq = dict(s.seq)
    loc = []
    for r,p in s.loc:
        if r == c:
            r = max(seq)+1
            seq[r] = 1
            p = ()
        loc.append((r,p))
    return F.alive(F.St(seq,s.cuts,loc,s.adj))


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
        # Stronger local test, even when c imposes no conditions whatsoever.
        keep = F.side(s,c,y)
        layer = F.keep(s,keep)
        relaxed = outside(layer,c)
        assert not any(at(layer,relaxed,d,b) for b in (0,1))
        reserve = freehub(s,[i for i in keep if not at(s,[i],c,y)])
        assert at(s,reserve,d,y)
        st['relaxed'] += 1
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
    rng = random.Random(12534)
    st = Counter()
    for _ in range(820):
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
