"""Check survival of witnesses restricted to clauses of pending formulas."""
import random
from collections import Counter
from itertools import product

import bis
import fast as F
import gen2
from keep2 import at
from split import freehub


def clauses(f, path=()):
    if F.lit(f):
        return [(path,)]
    a = clauses(f[1], path + (0,))
    b = clauses(f[2], path + (1,))
    return a + b if f[0] == '&' else [p + q for p in a for q in b]


def flat(f):
    if F.lit(f):
        return f
    return ('|',flat(f[1]),flat(f[2]))


def supports(s, E, z):
    cases = []
    no_cut = F.St({r: flat(f) if r in s.cuts else f for r,f in s.seq.items()},s.cuts,s.loc,s.adj)
    rest = [r for r in s.cuts if r != z]
    for cs in product(*(clauses(s.seq[r]) for r in rest)):
        selected = dict(zip(rest, cs))
        allowed = [i for i in range(s.n) if all(
            r not in selected or p in selected[r] for r,p in s.loc[2*i:2*i+2])]
        u = [i for i in allowed if all(r != z for r,p in s.loc[2*i:2*i+2])]
        W = freehub(no_cut, u)
        ds = []
        for b in (0,1):
            K = [i for i in allowed if all(
                r != z or p[0] == b for r,p in s.loc[2*i:2*i+2])]
            D = freehub(no_cut,K)
            U = freehub(no_cut,[i for i in K if i not in E])
            # any red, all red, z present, z red, z in red part
            ds.append((bool(D-E),bool(U),at(s,D,z,b),at(s,D-E,z,b),at(s,U,z,b)))
        cases.append((bool(W),bool(W-E),*ds))
    return cases


def inspect(s,e,m,st,trace):
    z,q = m
    E = {i for i,v in enumerate(e) if v}
    if not set(F.alive(s,cutsfree=s.cuts))-E: return
    st['strict'] += 1
    if q is None: return
    if not at(s,E,z,0):
        st['inactive'] += 1
        return
    st['active'] += 1
    C = supports(s,E,z)
    dead = any(i not in E and at(s,[i],z,q) for i in F.side(s,z,q))
    if not any(H[0] or G[0] for a,b,H,G in C): st['no resolved']+=1
    if not any(H[1] or G[1] for a,b,H,G in C): st['no disjoint']+=1
    if any(b for a,b,H,G in C): st['avoid']+=1
    elif dead and any(a for a,b,H,G in C): st['copy']+=1
    elif any(H[2] and G[2] and (H[0] or G[0]) for a,b,H,G in C): st['fuse']+=1
    else:
        st['failed']+=1
        if st['failed']<4:
            print('failed',trace,s.seq,m,dead,C,flush=True)
    if not dead and not any(b for a,b,H,G in C):
        st['live host']+=1
        if all(a or not (H[0] or G[0]) for a,b,H,G in C): st['all avoid']+=1
    if not any((H[2] and G[2] and (H[0] or G[0])) or b or (dead and a) for a,b,H,G in C):
        st['no carry']+=1


def check(draws=1800):
    st = Counter()
    rng = random.Random(12546)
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
                if q is not None and any(at(s,range(s.n),z,d) for d in (0,1)) and not at(s,[i for i,v in enumerate(e) if v],z,0):
                    st['unbalanced'] += 1
                    break
                inspect(s,e,m,st,trace)
                s,e = bis.lstep(s,e,m)
                s,e = bis.quotient(s,bis.early(s,e))
                trace.append(m)
    print(dict(st))


if __name__ == '__main__':
    check()
