"""a5: does every clause of the pending cuts have a resolved set with a late-only link?

A clause picks one conjunct at every conjunction of the pending cut formulas and both disjuncts.
R(F) is the largest set of links that lifts at the context roots and whose pending ends lie in the
clause F. ALL holds if R(F) has a late-only link for every F, SOME if this holds for some F.
The test follows random runs and records the first literal steps with links of both sides."""
import random, sys
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from itertools import product
import bis
import fast as F
import gen2
from keep2 import at
from switches import clauses, flat


def resolved(s):
    """for every clause the links of the resolved hub"""
    t = F.St({r: flat(f) if r in s.cuts else f for r, f in s.seq.items()}, s.cuts, s.loc, s.adj)
    for cs in product(*(clauses(s.seq[r]) for r in s.cuts)):
        F0 = dict(zip(s.cuts, map(set, cs)))
        ls = [i for i in range(s.n) if all(r not in F0 or p in F0[r] for r, p in s.loc[2*i:2*i+2])]
        k = F.keep(t, ls)
        # flat formulas are disjunctions, so only the context roots impose conditions
        yield cs, [ls[j] for j in F.alive(k)]


def verdict(s, e):
    v = [any(not e[i] for i in D) for _, D in resolved(s)]
    return 'ALL' if all(v) else 'SOME' if any(v) else 'NONE'


def job(a):
    part, draws = a
    rng = random.Random(61000+part); st = Counter()
    for trial in range(draws):
        n = rng.randrange(2, 6)
        A = gen2.formula(rng, n)
        lab = {i: rng.choice((1, -1, 2, -2, 3, 10+i)) for i in range(n)}
        s = gen2.sample(rng, A, lab, rng.choice((.5, 1)), rng.choice((.5, 1)))
        if s is None or s.n > 30: continue
        for _ in range(3):
            t = s; e = bis.early(t, [True]*t.n); two = 0; last = None; one = False
            while t.cuts:
                m = rng.choice(F.moves(t)); z, q = m
                if F.size(t, m) > 1500: st['cap'] += 1; break
                kind = 'compound'
                if q is not None:
                    h = [at(t, F.side(t, z, d), z, d) for d in (0, 1)]
                    kind = 'both' if all(h) else 'neither' if not any(h) else 'one'
                t, e = bis.lstep(t, e, m); t, e = bis.quotient(t, bis.early(t, e))
                if kind == 'both': two += 1
                if kind == 'one': one = True
                v = verdict(t, e)
                if not one:
                    st['two-sided steps', min(two, 3), 'last', kind, v] += 1
                    if two and v != 'ALL' and st['examples'] < 2:
                        print('not all',part,trial,m,t.seq,flush=True)
                        st['examples'] += 1
                    if last == 'ALL' and v != 'ALL': st['LOST'] += 1; print('LOST', m, t.seq, flush=True)
                else:
                    st['after a one-sided step', v] += 1
                last = v
                if one: break
    return st


if __name__ == '__main__':
    T = Counter()
    with ProcessPoolExecutor(3) as ex:
        for s in ex.map(job, [(p, int(sys.argv[1])) for p in range(8)]): T += s
    for q, v in sorted(T.items(), key=repr): print(v, q)
