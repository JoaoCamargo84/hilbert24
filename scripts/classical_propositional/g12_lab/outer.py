"""Test the cardinal inequalities used for G12 a5, without taking a quotient.

For every small input try every order and both orientations. Also test the
diagonal copies separately, even after a compound creates edges across them.
"""
from collections import Counter
import random

import fast as F
import bis
import gen2
from pumped import pumped
from keep2 import at


def weight(s):
    def nodes(t):
        return 1 if F.lit(t) else 1 + nodes(t[1]) + nodes(t[2])
    return sum(nodes(s.seq[z][1]) for z in s.cuts)


def descendants(s, e, m):
    t, r = bis.lstep(s, e, m)
    assert weight(t) + 1 == weight(s)
    assert t.n <= 3*s.n + s.n*s.n
    return t, r


def diagonal(s, a, b, ms):
    for m in ms:
        t, a = descendants(s, a, m)
        _, b = descendants(s, b, m)
        assert not any(x and y for x, y in zip(a, b))
        s = t
    n = sum(bis.early(s, a))
    k = sum(bis.early(s, b))
    assert n and k and n+k <= len(F.alive(s))
    return n, k


def runs(s, e, st):
    if not s.cuts:
        f = len(F.alive(s))
        assert 0 < sum(e) <= f
        return [((), f, sum(e), True)]
    out = []
    for m in F.moves(s):
        if F.size(s, m) > 350:
            return None
        z, q = m
        t, r = descendants(s, e, m)
        r = bis.early(t, r)
        sub = runs(t, r, st)
        if sub is None:
            return None
        one = False
        if q is not None:
            h, g = (at(s, range(s.n), z, d) for d in (q, 1-q))
            one = h != g
            if one:
                assert not any(e[i] and s.loc[2*i+d][0] == z for i in range(s.n) for d in (0, 1))
            if h and not g:
                base = F.literal(s, z, 1-q)
                n = base.n
                assert n > 0 and t.n >= 2*n
                for ms, f, _, _ in sub:
                    assert 2*F.late(base, ms) <= f
                    a, b = diagonal(t, [i < n for i in range(t.n)],
                                    [n <= i < 2*n for i in range(t.n)], ms)
                    assert a == b == F.late(base, ms)
                    st['doublings'] += 1
        pump = pumped(t, r)
        for ms, f, k, balanced in sub:
            if pump:
                assert k < f
                st['pumped suffixes'] += 1
            out.append(((m,)+ms, f, k, balanced and not one))
    return out


def check():
    rng = random.Random(12405)
    st = Counter()
    for _ in range(90):
        n = rng.choice((2, 3))
        s = gen2.sample(rng, gen2.formula(rng, n),
                        {i: rng.choice((1, -1, 2, -2, 3)) for i in range(n)}, .55, .8)
        if s is None or s.n > 9:
            continue
        rs = runs(s, bis.early(s, [True]*s.n), st)
        if rs is None:
            st['over 350'] += 1
            continue
        biggest = max(f for _, f, _, _ in rs)
        best_early = max(k for _, _, k, _ in rs)
        assert best_early <= biggest
        assert all(k < biggest or (k == f and ok) for _, f, k, ok in rs)
        st['complete inputs'] += 1
        st['runs'] += len(rs)
        st['maximal tight runs'] += sum(k == biggest for _, _, k, _ in rs)
    assert st['doublings'] and st['pumped suffixes'] and st['complete inputs']
    print(dict(st))


if __name__ == '__main__':
    check()
