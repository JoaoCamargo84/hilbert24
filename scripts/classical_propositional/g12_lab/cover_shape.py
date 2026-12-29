"""A red cover from sibling subformulas. Test every prefix until all choices are red."""
import random
from collections import Counter
from itertools import product

import bis
import fast as F
import gen2
from keep2 import at
from every_clause import resolved
from switches import supports, clauses


def inspect(s, e, history, st):
    if len(history) < 2:
        return
    active = sum(x[1] is not None for x in history)
    pts = [(tuple(c[0][0] for c in cs), any(not e[i] for i in D))
           for cs, D in resolved(s)]
    if all(v for cs, v in pts):
        st[active, 'ALL'] += 1
        return
    if not any(v for cs, v in pts):
        print('NONE', history, s.seq, flush=True)
        raise AssertionError
    clean = {cs for cs, v in pts if not v}
    A = tuple(s.cuts)
    cylinders = [(z,q) for j,z in enumerate(A) for q in (0,1) if all(p[j]!=q for p in clean)]
    uniform = [q for q in (0,1) if (q,)*len(A) not in clean]
    st[active, 'some', bool(cylinders), len(uniform)] += 1
    # One monochrome side of every root different from z,
    # or an arbitrary red at fixed z with the opposite side forced?
    E = {i for i,v in enumerate(e) if v}
    for z in A:
        if not F.lit(s.seq[z][1]) or not at(s,E,z,0): continue
        C = supports(s,E,z)
        if any(r for w,r,H,G in C):
            st[active,'red skips']+=1
            continue
        if not any(w for w,r,H,G in C):
            st[active,'forced']+=1
            continue
        forced=any(not w and (H[0] or G[0]) for w,r,H,G in C)
        both=any(H[2] and G[2] and (H[0] or G[0]) for w,r,H,G in C)
        for q in (0,1):
            if any(not e[i] and at(s,[i],z,q) for i in F.side(s,z,q)): continue
            j=A.index(z)
            rest = A[:j]+A[j+1:]
            which=[]
            for d in (0,1):
                sl=[item for cs,item in zip(product(*(clauses(s.seq[r]) for r in rest)),C)
                    if all(c[0][0]==d for c in cs)]
                which.append(any(H[2] and G[2] and (H[0] or G[0]) for w,r,H,G in sl))
            st[active, 'block', forced, both, tuple(which)] += 1
            if st['shown'] < 10 or not both:
                st['shown'] += 1
                print('case',history,[(r,s.seq[r]) for r in A],(z,q),cylinders,
                      uniform,len(clean),len(pts),sorted(clean)[:8],forced,both,which,flush=True)


def check(draws=2300):
    st = Counter()
    rng=random.Random(12565)
    for _ in range(draws):
        n=rng.randrange(3,7)
        A=gen2.formula(rng,n)
        lab={i:rng.choice((1,-1,2,-2,3,10+i)) for i in range(n)}
        s=gen2.sample(rng,A,lab,rng.choice((.65,1)),rng.choice((.65,1)))
        if s is None or s.n>34: continue
        e=bis.early(s,[True]*s.n)
        st['inputs']+=1
        history=[]
        while s.cuts:
            inspect(s,e,history,st)
            if sum(x[1] is not None for x in history)>=2: break
            moves=[]
            for z,q in F.moves(s):
                if F.size(s,(z,q))>1000: continue
                if q is not None and not at(s,[i for i,v in enumerate(e) if v],z,0):continue
                dead=q is not None and any(not e[i] and at(s,[i],z,q) for i in F.side(s,z,q))
                moves.extend([(z,q)]*(1 if dead else 5))
            if not moves: break
            m=rng.choice(moves)
            history.append(m)
            s,e=bis.lstep(s,e,m)
            s,e=bis.quotient(s,bis.early(s,e))
    print(dict(st))


if __name__ == '__main__':
    check()
