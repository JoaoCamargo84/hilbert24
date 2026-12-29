"""Seek the first possible loss of a resolved witness on matched prefixes."""
import random
from collections import Counter
from itertools import product

import bis
import fast as F
import gen2
from switches import flat, clauses
from split import freehub
from keep2 import at


def resolves(s):
    unrestricted = F.St({r:flat(v) if r in s.cuts else v for r,v in s.seq.items()},
                        s.cuts,s.loc,s.adj)
    for picks in product(*(clauses(s.seq[r]) for r in s.cuts)):
        choice = dict(zip(s.cuts, picks))
        allowed = [i for i in range(s.n) if all(
            r not in choice or p in choice[r] for r,p in s.loc[2*i:2*i+2])]
        yield unrestricted, allowed, freehub(unrestricted,allowed)


def extra(s,e):
    return any(not e[i] for _,_,M in resolves(s) for i in M)


def cases(s,e,m):
    z,q = m
    dead = any(not e[i] and at(s,[i],z,q) for i in F.side(s,z,q))
    missing = not any(e[i] and at(s,[i],z,0) for i in range(s.n))
    skip = red = False
    for t,ls,_ in resolves(s):
        sub = [i for i in ls if all(r!=z for r,p in s.loc[2*i:2*i+2])]
        A = freehub(t,sub)
        skip |= bool(A)
        red |= any(not e[i] for i in A)
    return dead,missing,skip,red


def check():
    rng = random.Random(12552)
    st = Counter()
    for _ in range(530):
        n = rng.randrange(2,7)
        A = gen2.formula(rng,n)
        lab = {i:rng.choice((1,-1,2,-2,3,10+i)) for i in range(n)}
        s = gen2.sample(rng,A,lab,rng.choice((.5,1)),rng.choice((.5,1)))
        if s is None or s.n>40: continue
        e = bis.early(s,[True]*s.n)
        seen = False
        st['inputs']+=1
        steps = 0
        while s.cuts:
            m = rng.choice(F.moves(s))
            if F.size(s,m)>1500:
                st['cap']+=1
                break
            t,f = bis.lstep(s,e,m)
            f = bis.early(t,f)
            steps += 1
            new = extra(t,f)
            if steps==2:
                assert seen or new
                st['initialized']+=1
            if seen and not new:
                assert m[1] is not None
                d,k,b,r = cases(s,e,m)
                assert not d and b and not r
                st['loss before unbalanced' if not k else 'loss at unbalanced']+=1
            if m[1] is not None and any(at(s,range(s.n),m[0],b) for b in range(2)):
                if not at(s,[i for i,v in enumerate(e) if v],m[0],0):
                    st['unbalanced']+=1
                    break
            s,e = bis.quotient(t,f)
            seen = new
        else:
            st['final']+=1
            assert seen and len(F.alive(s))>sum(e)>0
    print(dict(st))


if __name__ == '__main__':
    check()
