"""Seed 12522. Test witnesses using only one side of every pending cut."""
import random
from collections import Counter

import bis
import fast as F
import gen2
from keep2 import at
from split import freehub


def pure(s, b, special=None, mode=0):
    # b side at every pending root, except special omitted (1) or opposite (2)
    use=[i for i in range(s.n) if all(
        r not in s.cuts or (p[0] == (b if r!=special else (-1 if mode==1 else 1-b)))
        for r,p in s.loc[2*i:2*i+2])]
    return freehub(s,use)


def study(s,e,m,st):
    z,q=m
    E={i for i in range(s.n) if e[i]}
    P=set(F.alive(s,cutsfree=s.cuts))
    if not P-E: return
    st["strict"]+=1
    C=[pure(s,b) for b in (0,1)]
    if not (C[0]|C[1])-E: st["not pure"]+=1
    for d in (0,1):
        if not C[d]: st["pure missing"]+=1
    if q is None or not at(s,E,z,0): return
    st["strict, early active"]+=1
    for d in (0,1):
        if not at(s,C[d],z,d): st["pure doesn't touch"]+=1
    if any(pure(s,b,z,1)-E for b in (0,1)):
        st["witness avoids"]+=1
    elif any((C[b]-E and at(s,pure(s,b,z,2),z,1-b)) for b in (0,1)):
        st["compatible"]+=1
    else:
        st["difficult"]+=1
        t,f=bis.lstep(s,e,m)
        a=bis.early(t,f)
        J=pure(t,0)|pure(t,1)
        if not any(not a[i] for i in J): st['no pure descendant']+=1
        if any(not f[i] for i in J): st['other ancestor']+=1
        if any(f[i] and not a[i] for i in J): st['new witness']+=1

def check(draws=2000):
    st = Counter()
    rng = random.Random(12522)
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
                if m[1] is None or all(at(s,range(s.n),m[0],i) for i in (0,1)): study(s,e,m,st)
                s,e = bis.lstep(s,e,m)
                s,e = bis.quotient(s,bis.early(s,e))
    print(dict(st))


if __name__ == '__main__':
    check()
