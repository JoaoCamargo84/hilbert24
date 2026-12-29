"""Check survival of witnesses restricted to clauses of pending formulas."""
import random
from collections import Counter
from itertools import product
from switches import supports, clauses, flat

import bis
import fast as F
import gen2
from keep2 import at
from split import freehub


def inspect(s,e,m,st,trace):
    z,q=m
    if q is None: return
    E = {i for i,v in enumerate(e) if v}
    if not set(F.alive(s,cutsfree=s.cuts))-E: return
    C=supports(s,E,z)
    dead = any(i not in E and at(s,[i],z,q) for i in F.side(s,z,q))
    if not any(H[0] or G[0] for a,b,H,G in C): return
    st['extra']+=1
    t,f=bis.lstep(s,e,m)
    no_cut=F.St({r:flat(v) if r in t.cuts else v for r,v in t.seq.items()},t.cuts,t.loc,t.adj)
    for (a,b,H,G),cs in zip(C,product(*(clauses(t.seq[r]) for r in t.cuts))):
        if not (H[0] or G[0]): continue
        selected=dict(zip(t.cuts,cs))
        allowed=[i for i in range(t.n) if all(
            r not in selected or p in selected[r] for r,p in t.loc[2*i:2*i+2])]
        kind = 'avoid' if b else 'fuse' if H[2] and G[2] else 'copy' if dead else 'uncovered'
        if kind=='uncovered':
            assert a
            st[kind]+=1
            continue
        if kind=='copy':
            assert a
            assert freehub(no_cut,[i for i in allowed if not f[i]])
        assert any(not f[i] for i in freehub(no_cut,allowed))
        st[kind]+=1


def check(draws=580):
    st = Counter()
    rng = random.Random(12550)
    for _ in range(draws):
        n = rng.randrange(2, 7)
        A = gen2.formula(rng,n)
        lab = {i: rng.choice((1,-1,2,-2,3,10+i)) for i in range(n)}
        orig = gen2.sample(rng,A,lab,rng.choice((.5,1)),rng.choice((.5,1)))
        if orig is None or orig.n > 40:
            continue
        st['inputs'] += 1
        for _ in range(2):
            s = orig
            e = bis.early(s,[True]*s.n)
            trace = []
            while s.cuts:
                m = rng.choice(F.moves(s))
                z,q=m
                if F.size(s,m) > 1800:
                    st['cap'] += 1
                    break
                inspect(s,e,m,st,trace)
                s,e = bis.lstep(s,e,m)
                s,e = bis.quotient(s,bis.early(s,e))
                trace.append(m)
    print(dict(st))


if __name__ == '__main__':
    check()
