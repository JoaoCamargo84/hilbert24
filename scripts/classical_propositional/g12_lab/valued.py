"""Stronger witnesses for a5. Resolve all top cut conjuncts simultaneously.

Seed 12521. Test against every valuation of the pending cuts, not just
the two projections at the current literal. Also test the two disjoint
copies of a part avoiding the literal, on the unquotiented children.
"""
import random
from collections import Counter
from itertools import product

import bis
import fast as F
import gen2
from keep2 import at
from split import freehub


def valuations(s, e):
    witness = set(F.alive(s, cutsfree=s.cuts)) - e
    if not witness:
        return False, False, False
    some = same = False
    for bits in product(range(2), repeat=len(s.cuts)):
        take = dict(zip(s.cuts, bits))
        use = [i for i in range(s.n) if all(
            r not in take or take[r] == p[0] for r,p in s.loc[2*i:2*i+2])]
        if witness.intersection(use) and freehub(s, use) - e:
            some = True
            if len(set(bits)) <= 1:
                same = True
                break
    return True, some, same


def test(s, e, m, st):
    z, q = m
    E = {i for i, b in enumerate(e) if b}
    all_t = [at(s, range(s.n), z, d) for d in (0, 1)]
    all_e = [at(s, E, z, d) for d in (0, 1)]
    proj = [at(s, F.side(s,z,d), z,d) for d in (0, 1)]
    assert all_e[0] == all_e[1]
    st['present but missing projection'] += int(proj != all_t)
    if not any(all_e) and proj[q]:
        st['extra host'] += 1
        t, flags = bis.lstep(s,e,m)
        assert sum(flags) == len(E)
        start = sum(1 for i in F.side(s,z,q) if all(
            r != z for r,p in s.loc[2*i:2*i+2]))
        inside = [start+k for k,i in enumerate(F.side(s,z,1-q)) if i in E]
        assert not any(flags[i] for i in inside)
        assert len(F.alive(F.keep(t, inside))) == len(E)
        assert len(F.alive(t)) >= 2*len(E)
    return 'both' if all(all_t) else 'one' if any(all_t) else 'none'


def check(draws=800):
    st = Counter()
    rng = random.Random(12521)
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
            for_first = True
            prev = (False, False, False)
            while s.cuts:
                m = rng.choice(F.moves(s))
                if F.size(s,m) > 1800:
                    st['cap'] += 1
                    break
                label = 'compound' if m[1] is None else test(s,e,m,st)
                s,e = bis.lstep(s,e,m)
                s,e = bis.quotient(s,bis.early(s,e))
                E = {i for i,b in enumerate(e) if b}
                new = valuations(s,E)
                if new[0]:
                    st['strict'] += 1
                    if not new[1]:
                        st['no valuation'] += 1
                    if not new[2]:
                        st['no constant valuation'] += 1
                if label != 'one':
                    for k,key in enumerate(('strict','valuation','constant')):
                        if prev[k] and not new[k]:
                            st['lost '+key+' at '+label] += 1
                        if for_first and label == 'both' and not new[k]:
                            st['first misses '+key] += 1
                for_first &= label in ('compound','none')
                prev = new
    print(dict(st))


if __name__ == '__main__':
    check()
