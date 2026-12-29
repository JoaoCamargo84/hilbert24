"""Seed 12545. Are the additional free couples themselves sufficient?"""
import random
from collections import Counter

import bis
import fast as F
import gen2
from keep2 import at
from pure import pure
from split import freehub


def study(s,e,m,st):
    z,q=m
    E={i for i,v in enumerate(e) if v}
    P=set(F.alive(s,cutsfree=s.cuts))
    if not P-E: return
    st["strict"]+=1
    W=freehub(s,sorted(P-E))
    if W: st["disjoint"]+=1
    if not W:
        live=set(F.alive(s))
        st["without",len(s.cuts), bool(live-E),bool(P-live),bool(P-E and any(at(s,P-E,z,d) for d in (0,1)))]+=1
        if not any(at(s,P-E,c,d) for c in s.cuts for d in (0,1)): st["without, context only"]+=1
        if any(pure(s,b)-E for b in (0,1)): st["pure witness"]+=1
        else: st["no pure witness"]+=1
        if freehub(s,[i for i in range(s.n) if all(r not in s.cuts for r,p in s.loc[2*i:2*i+2])])-E: st["without, permanent extra"]+=1
        if any(not at(s,E,c,0) for c in s.cuts):st["without, inactive"]+=1
    if not W: return
    if any(freehub(s,[i for i in W if all(r not in s.cuts or p[0]==b for r,p in s.loc[2*i:2*i+2])]) for b in (0,1)): st["pure disjoint"]+=1
    if any(freehub(s,[i for i in W if all(r not in s.cuts or r==c for r,p in s.loc[2*i:2*i+2])]) for c in s.cuts): st["one disjoint"]+=1
    if F.size(s,m)>1300 or (q is not None and not all(at(s,range(s.n),z,d) for d in (0,1))): return
    t,f=bis.lstep(s,e,m)
    f=bis.early(t,f)
    if not freehub(t,[i for i,b in enumerate(f) if not b]): st['lost '+str(q)]+=1

def check(draws=2500):
    st = Counter()
    rng = random.Random(12545)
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
            while s.cuts:
                m = rng.choice(F.moves(s))
                if F.size(s,m) > 1800:
                    st['cap'] += 1
                    break
                study(s,e,m,st)
                s,e = bis.lstep(s,e,m)
                s,e = bis.quotient(s,bis.early(s,e))
    print(dict(st))


if __name__ == '__main__':
    check()
