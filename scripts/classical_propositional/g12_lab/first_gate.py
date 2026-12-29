"""Look for a direct obstruction at first active literal cuts.

For an early hub without previous strictness, remove one side of the
literal and check what other cut tokens lose all their neighbours in the
free hub. Test both possible sides of each literal in the same state.
"""
import random
from collections import Counter
import gen2
import bis
import fast as F
from split import freehub
from keep2 import at


def lost(s, P, z, d):
    # Exclude side d of z, then search for an opposite token orphaned elsewhere.
    avail = freehub(s,F.side(s,z,1-d))
    live = sum(3 << (2*i) for i in avail)
    out = set()
    for i in avail:
        for t in (2*i,2*i+1):
            r,p = s.loc[t]
            if r not in s.cuts or r == z or p[0] == d:
                continue
            if not any((s.adj[t] & live) >> u & 1 and a == r and b[0] == d
                       for u,(a,b) in enumerate(s.loc)):
                out.add(r)
    return out


def check():
    st = Counter()
    rng = random.Random(12531)
    for _ in range(1500):
        n = rng.randrange(2,7)
        A = gen2.formula(rng,n)
        lab = {i:rng.choice((1,-1,2,-2,3,10+i)) for i in range(n)}
        s = gen2.sample(rng,A,lab,rng.choice((.5,1)),rng.choice((.5,1)))
        if s is None or s.n>40:
            continue
        st['inputs']+=1
        e = bis.early(s,[True]*s.n)
        while s.cuts:
            P = set(F.alive(s,cutsfree=s.cuts))
            E = {i for i,b in enumerate(e) if b}
            assert all(at(s,E,z,0)==at(s,E,z,1) for z in s.cuts)
            for z in s.cuts:
                if not F.lit(s.seq[z][1]) or not at(s,E,z,0):
                    continue
                D = [lost(s,P,z,d) for d in range(2)]
                flag = 'already strict' if P-E else 'equal'
                st[flag] += 1
                if not any(D): st['no orphan '+flag] += 1
                if all(D): st['both '+flag] += 1
                if not any(any(not at(s,freehub(s,F.side(s,z,1-d)),r,d)
                               for r in D[d]) for d in range(2)):
                    st['no side emptied '+flag] += 1
            todo = [m for m in F.moves(s) if m[1] is None]
            if not todo: break
            m=rng.choice(todo)
            if F.size(s,m)>1800:
                st['cap']+=1
                break
            s,e=bis.lstep(s,e,m)
            s,e=bis.quotient(s,bis.early(s,e))
    print(dict(st))


if __name__ == '__main__':
    check()
