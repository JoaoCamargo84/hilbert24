"""Check survival of witnesses restricted to clauses of pending formulas."""
import random
from collections import Counter

import bis
import fast as F
import gen2
from keep2 import at
from split import freehub
from switches import supports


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
    dead = any(i not in E and at(s,[i],z,q) for i in F.side(s,z,q))
    if dead: return
    C = supports(s,E,z)
    if any(b for a,b,H,G in C): st['avoid']+=1
    else:
        st['all hosts live']+=1
        if any(a for a,b,H,G in C): st['optional']+=1
        if any(a and (H[0] or G[0]) for a,b,H,G in C): st['optional with witness']+=1
        wi=[(b,H,G) for a,b,H,G in C if H[0] or G[0]]
        if not wi: st['no witness']+=1
        if not any(H[2] and G[2] for b,H,G in wi): st['no compatible']+=1
        if any(not (H[2] and G[2]) for b,H,G in wi): st['incompatible']+=1
        if any(at(s,E,r,0) for r in s.cuts if r!=z): st['other active']+=1
        if any(at(s,range(s.n),r,0) or at(s,range(s.n),r,1) for r in s.cuts if r!=z): st['other used']+=1
        st['count',len(s.cuts),q]+=1
        t,f=bis.lstep(s,e,m)
        f=bis.early(t,f)
        ctx=[i for i in range(t.n) if all(r not in t.cuts for r,p in t.loc[2*i:2*i+2])]
        if any(not f[i] for i in freehub(t,ctx)): st['permanent']+=1
        if st['all hosts live']<=3:
            print(s.seq,trace,m,wi[:3],[(i,e[i],*s.loc[2*i:2*i+2]) for i in range(min(s.n,40))],flush=True)
def check(draws=2700):
    st = Counter()
    rng = random.Random(12547)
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
