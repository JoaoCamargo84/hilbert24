"""Check survival of witnesses restricted to clauses of pending formulas."""
import random
from collections import Counter

import bis
import fast as F
import gen2
from keep2 import at
from split import freehub


def inspect(s,e,m,st,trace):
    z,q = m
    E = {i for i,v in enumerate(e) if v}
    if not set(F.alive(s,cutsfree=s.cuts))-E: return False
    st['strict'] += 1
    ds = {b: [i for i in F.side(s,z,b) if i not in E and at(s,[i],z,b)] for b in range(2)}
    if q is None: return False
    if not at(s,E,z,0): return False
    st['active']+=1
    if ds[q]: return True
    st['live host']+=1
    A=[i for i in range(s.n) if all(r!=z for r,p in s.loc[2*i:2*i+2])]
    if freehub(s,[i for i in A if i not in E]):
        st['D avoids']+=1
        return False
    if freehub(s,A)-E:
        st['W avoids']+=1
        return False
    st['last case']+=1
    st['last case',len(trace),sum(k[1]!=None for k in trace),any(k[2] for k in trace),len(s.cuts)]+=1
    if any(at(s,E,r,0) for r in s.cuts if r!=z): st['other active']+=1
    if F.alive(F.keep(s,[i for i in A if i in E])): st['E avoids']+=1
    if len(s.cuts)==1: return False
    if not freehub(s,[i for i in range(s.n) if i not in E and all(r not in s.cuts or r==z for r,p in s.loc[2*i:2*i+2])]):
        st['needs other cut']+=1
    t,f=bis.lstep(s,e,m)
    f=bis.early(t,f)
    if not freehub(t,[i for i,b in enumerate(f) if not b]):
        st['loses disjoint']+=1
    if st['other active']<=3:
        print(trace,m,len(s.cuts), [(i,e[i],*s.loc[2*i:2*i+2]) for i in range(min(s.n,30))],flush=True)
    return False


def check(draws=4500):
    st = Counter()
    rng = random.Random(12548)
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
                dead = inspect(s,e,m,st,trace)
                s,e = bis.lstep(s,e,m)
                s,e = bis.quotient(s,bis.early(s,e))
                trace.append((*m,dead))
    print(dict(st))


if __name__ == '__main__':
    check()
