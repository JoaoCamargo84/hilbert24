"""Finite checks of the root tests of G12 a3 and a4.

The reference G8b enumerator supplies the positive rectangles by the
representation theorem. Incidence on the other side is calculated from
the original indices. Compare against direct early collection separately.
"""
from itertools import permutations, product
from typing import NamedTuple

if __package__:
    from . import check_g8h as c, check_g8k as k, hughes_cut as h, g12_paths as paths
else:
    import check_g8h as c
    import check_g8k as k
    import hughes_cut as h
    import g12_paths as paths


class Observation(NamedTuple):
    agreement: bool
    contact: bool
    weights: tuple
    targets: int


def slots(n, site, near, names):
    units = [[] for _ in range(n)]
    for x, i in names.items():
        for b in (0, 1):
            r, p = site(x, b)
            friends = tuple(sorted((j, d) for y, j in names.items() for d in (0, 1)
                                   if near(x, b, y, d)))
            units[r].append((i, b, p, friends))
    return tuple(tuple(sorted(u)) for u in units)


def naming(g):
    a = paths.indices(g)
    return slots(len(g.seq), lambda x, b: a.loc[2*x+b],
                 lambda x, b, y, d: a.adj[2*x+b] & (1 << (2*y+d)), {i: i for i in range(a.n)})


def compatible(w, probe, labels):
    site, near, language = probe
    terms = language(w)
    if len(terms)*2 != sum(map(len, labels)):
        return False
    return any(slots(len(labels), site, near, dict(zip(terms, p))) == labels
               for p in permutations(range(len(terms))))


def inspect_cut(cut, *, schedules=None, first=True):
    s = h.encode(*cut)
    old = c.earlier(*cut)
    assert old and max(map(c.links, old)) <= 7
    forms = dict(enumerate(s.graph.seq))
    words, probe = paths.ranked(paths.indices(s.graph), forms, s.cuts, True, 60,
                                first_defect=first, schedules=schedules)
    assert words
    choices = [naming(p) for p in old]
    alphabet = list(map(set, zip(*choices)))
    # All singletons suffice for separation. Include the full box per
    # coordinate to check the universal condition on mixed assignments.
    sets = [[(v,) for v in a] + [list(a)] for a in alphabet]

    def positive(box):
        return any(all(v in r for v, r in zip(color, box)) for color in choices)

    def force(test):
        return any(positive(box) and all(map(test, product(*box))) for box in product(*sets))

    hits = [force(lambda a: compatible(w, probe, a)) for w in words]
    contact = any(hits)
    agreement = all(hits) and not force(lambda a: all(not compatible(w, probe, a) for w in words))
    if schedules is None:
        new = h.results(s, early=True, limit=48)
        assert new
        assert contact == any(c.among(t, old) for t in new)
        assert agreement == c.same(new, old)
    else:
        # Only a positive and a negative witness together are conclusive.
        assert len(words) == len(schedules) and contact and not all(hits)
    return Observation(agreement, contact, tuple(len(probe[2](w)) for w in words), len(choices))


def named():
    for name, cut, _ in c.examples():
        if name in ('identity', 'context', 'twice'):
            yield name, inspect_cut(cut)
    yield 'Gap.cut', inspect_cut(k.gap(), schedules=[(0, 1, 0, 0, 0, 0, 0), (0,)*7])
    yield 'Gap.lost', inspect_cut(k.lost())
