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
from switches import clauses, flat


def supply(s,d,b,st):
    live=set(F.alive(s))
    no_cut=F.St({r:flat(v) if r in s.cuts else v for r,v in s.seq.items()},s.cuts,s.loc,s.adj)
    for clause in clauses(s.seq[d][1+b], (b,)):
        W = freehub(no_cut,[i for i in range(s.n) if i not in live and all(
            r not in s.cuts or (r==d and p in clause) for r,p in s.loc[2*i:2*i+2])])
        assert W and at(s,W,d,b)
        st['all clauses']+=1


def inspect(st,orig):
    a, = orig.cuts
    disj = int(orig.seq[a][1][0]=='&')
    y = 1-disj
    s = F.compound(orig,a)
    for c,q in F.moves(s):
        d, = [r for r in s.cuts if r!=c]
        if not at(s,range(s.n),c,disj):
            supply(s,c,y,st)
            st['first']+=1
            continue
        if F.size(s,(c,q))>1800:
            st['cap']+=1
            continue
        t = F.step(s,(c,q))
        supply(t,d,y,st)
        st['second']+=1


def check():
    rng = random.Random(12551)
    st = Counter()
    for _ in range(850):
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
