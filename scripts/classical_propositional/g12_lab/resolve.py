"""Check survival of witnesses restricted to clauses of pending formulas."""
import random
from collections import Counter
from itertools import product
from switches import clauses, flat

import bis
import fast as F
import gen2
from keep2 import at
from split import freehub


def inspect(s,e,m,st,trace):
    E = {i for i,v in enumerate(e) if v}
    active = [r for r in s.cuts]
    no_cut = F.St({r: flat(f) if r in s.cuts else f for r,f in s.seq.items()},s.cuts,s.loc,s.adj)
    extra = False
    for assignment in product(*(clauses(s.seq[r]) for r in active)):
        selected = dict(zip(active, assignment))
        allowed = [i for i in range(s.n) if all(
            r not in selected or p in selected[r] for r,p in s.loc[2*i:2*i+2])]
        assert freehub(no_cut, [i for i in allowed if i in E])
        st['nonempty']+=1
        if not extra and freehub(no_cut,allowed)-E: extra=True
    if set(F.alive(s,cutsfree=s.cuts))-E:
        st['strict']+=1
        if extra: st['resolved']+=1
    if not extra or m[1] is not None: return
    t,f=bis.lstep(s,e,m)
    f=bis.early(t,f)
    N=F.St({r:flat(u) if r in t.cuts else u for r,u in t.seq.items()},t.cuts,t.loc,t.adj)
    for assignment in product(*(clauses(t.seq[r]) for r in t.cuts)):
        selected=dict(zip(t.cuts,assignment))
        K=[i for i in range(t.n) if all(
            r not in selected or p in selected[r] for r,p in t.loc[2*i:2*i+2])]
        if any(not f[i] for i in freehub(N,K)):
            st['compound survived']+=1
            return
    raise AssertionError((trace,m))


def check(draws=450):
    st = Counter()
    rng = random.Random(12549)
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
