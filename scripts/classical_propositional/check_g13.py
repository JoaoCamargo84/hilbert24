"""Bounded checks for G13. See docs/classical/propositional/experiments.md. Run without -O.

  families    A1: for a small instance of every scheme outside a least family, a path of that family
  loops       D1: the two directed loops, and an endless path without exchanges
  shares      E1: `Separate` against the results, the count of Conjecture 1, and its counterexample
  contracted  E2: the two criteria against the results if the cut formula is contracted
  timing      E3 and E4: the ranked paths against the results of early and of late collection
  sides       F1: a side rule above and below a cut, in full LK with units
  tokens      H1: the values of Ψ on πₙ and on its collected form
  widths      H2: raw transpositions that lose a clique of width s
  total       I1: the test, the repairs and the results on Annals proofs outside the image
  whole       I2: the test for unused formulas, closure without Mix, and the failure with Mix
  constants   I3: early collection against G7e at literals and constants, and the criterion

Nothing here is used in a proof. The answers are the Lean theorems. A search that ends at a bound
proves nothing and is counted as such. The examples for B1, C1, G1 and I4 are checked in Lean only.
"""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from itertools import product
import random

if __package__:
    from . import (check_g7e as e7, check_g8g as g8, check_g8h as c, check_g8j as j8, check_g8k as k, check_g11 as g,
                   check_g11c as c11, check_g12 as c12, g12_paths as paths, g12_probes as probe,
                   hughes_cut as h, lk_weak as w, unit_cut as u)
    from .check_g8a import paired
    from .compound_cut import dual
else:
    import check_g7e as e7
    import check_g8g as g8
    import check_g8h as c
    import check_g8j as j8
    import check_g8k as k
    import check_g11 as g
    import check_g11c as c11
    import check_g12 as c12
    import g12_paths as paths
    import g12_probes as probe
    import hughes_cut as h
    import lk_weak as w
    import unit_cut as u
    from check_g8a import paired
    from compound_cut import dual

SEED = 1301
STATES = 1200   # proofs kept on each side of a path search
GROW = 3        # rules by which a proof may exceed the ends of a path, one more for two schemes
DRAWS = 500     # random proofs in a pool
CUTS = 250      # random cuts with single copies
COPIED = 60     # random cuts with a contracted or unused leaf
CUT = 6         # links of both inputs of a random cut
EARLY = 40      # links of a state while garbage is collected first
RUN = 400       # the same in a single run on the counterexample
LATE = 32       # links of a state while garbage is collected last
LITERAL = 40    # cuts on literals for the time of collection
WORDS = 8       # links on a ranked path
REPAIRS = 25    # random pairs of each kind for the repairs
UNITS = 260     # random cuts with units
SIZE = 8        # vertices of one input with units
SIDE = 4        # the same for the side rules, where all orders are followed


# A1. The least families, as in the table of docs/classical/propositional/finite-families.md.

TRIM = ('o2b wun_or2 wun_ctr wmixL wandR o4 o3a o3b o3d m2un_or2 m2un_ctr m2side_or2 m2side_ctr m2and '
        'm2mixL m2andL m2andR m1R m1L flip absorb').split()
TINY = ('drop o2b ww wun_or2 wun_ctr wandL wandR o3a o3b o3d m2un_or2 m2un_ctr m2side_or2 m2side_ctr '
        'm2wk m2and m2andL m2andR m1R m1L flip').split()
WITH_MIX = [n for n in g.MIXLESS if n not in ('exchange', 'swap', 'drop')]
SETTINGS = {'L1': (TRIM, WITH_MIX, False, 21), 'L2': (TINY, list(g.MIXLESS), True, 21),
            'L3': (TRIM+['absorbT'], WITH_MIX+['exchT', 'exchTT', 'absorbT'], False, 22),
            'L4': (TINY+['dropT'], list(g.TOPS), True, 22)}


def families(stats, part, parts):
    todo = []
    for name, (least, known, mf, size) in SETTINGS.items():
        assert len(least) == len(set(least)) == size and set(least) <= set(known)
        old = [] if name in ('L1', 'L2') else SETTINGS['L1' if name == 'L3' else 'L2'][1]
        todo += [(name, least, n, mf) for n in known if n not in least and n not in old]
    for name, least, n, mf in todo[part::parts]:
        mode = True, False, name in ('L3', 'L4'), mf
        pair = g.instance(g.TOPS[n], mode)
        if pair is None:
            stats[f'families: {name}, schemes with a Mix, no instance without Mix'] += 1
            continue
        path, log = g.search(*pair, {s: g.TOPS[s] for s in least}, mode, states=STATES,
                             grow=GROW+(n in ('wun_or1', 'm2side_or1')))
        if path is None:
            stats[f'families: {name}, no path within the bounds: {n}'] += 1
        else:
            g.verify(path[0], mode)
            stats[f'families: {name}, paths found'] += 1


# D1. Directed loops.

def loops(stats):
    pq = w.lit('p'), w.lit('q')
    base = 'ax', 'a', 'b', w.lit('r')
    ww = [('W', x, f, ('W', y, e, base)) for (x, f), (y, e) in
          ((('x', pq[0]), ('y', pq[1])), (('y', pq[1]), ('x', pq[0])))]
    assert ww[0] != ww[1] and g.sound(*ww)
    step = {n: g.TOPS['ww'] for n in ['ww']}
    assert all(any(y == b for y in g.applications(a, step['ww'], w.Fresh('k'), True, False))
               for a, b in (ww, ww[::-1]))
    stats['loops: two exchanges of weakenings'] += 1

    def marked(n):
        t = 'ax', 'x1', 'b', w.lit('r')
        for _ in range(n):
            t = 'mark', 'x1', t
        return 'and', 'x', 'x0', ('W', 'x0', pq[0], ('ax', 'a', 'c', w.lit('s'))), 'x1', t
    for n in range(4):
        # M1 adds a mark at a root that has marks already, and M2 joins two of them.
        assert any(y == marked(n+1) for y in g.applications(marked(n), g.TOPS['m1R'], w.Fresh('k'), True, False))
        assert g.sound(marked(n), marked(n+1))
        if n:
            stats['loops: M1 and M2, cycles of length two'] += any(
                w.replace(marked(n+1), p, y) == marked(n) for p, x in w.positions(marked(n+1))
                for y in g.applications(x, g.TOPS['m2idem'], w.Fresh('k'), True, False))
        stats['loops: steps M1 of one endless path'] += 1
    assert stats['loops: M1 and M2, cycles of length two'] == 3


# E1. Conjecture 1.

def crossed():
    """The pair of `Crossed.facts`, the identity and a proof with one Mix less."""
    a = '|', ('|', 1, 2), ('&', -1, -2)
    x = paired([a], [(0, 0, 0), (0, 1, 0), (0, 0, 1), (0, 1, 1)], [(1, 3)])
    y = paired([dual(a), 1, 2, ('&', -1, -2)],
               [(0, 0, 0), (1,), (0, 0, 1), (2,), (0, 1, 0), (3, 0), (0, 1, 1), (3, 1)],
               [(0, 2), (0, 4), (0, 6), (2, 4), (2, 6), (5, 7)])
    return x, 0, y, 0


def shares(stats, part):
    def compare(cut, name):
        x, i, y, j = cut
        new = c11.early(*cut, EARLY)
        if new is None:
            stats[f'shares: {name}, beyond the bound'] += 1
            return
        part = c.common(new, c.earlier(*cut))
        level, clean = c11.balance(x, i) == c11.balance(y, j) == 0, k.clean(*cut)
        assert clean == (part == 'the results of G8b'), cut
        assert level or not clean
        stats[f'shares: {name}, Separate {clean}, both balanced {level}'] += 1
    rng = random.Random(SEED+part)
    if part == 0:
        # Both inputs are balanced, but not all runs with early collection give a result of G8b.
        cut = x, i, y, j = crossed()
        assert c11.balance(x, i) == c11.balance(y, j) == c.mixes(x) == c.mixes(y) == 0 and not k.clean(*cut)
        old, runs = c.earlier(*cut), [k.one_run(h.encode(*cut), rng, True, RUN) for _ in range(12)]
        good = [c.among(r, old) for r in runs if r]
        assert True in good and False in good
        stats['shares: the counterexample, runs with a result of G8b'] += good.count(True)
        stats['shares: the counterexample, runs with another result'] += good.count(False)
    for cut in c12.cuts(rng, c12.pool(rng, DRAWS, .3), CUTS, k.single):
        compare(cut, 'random cuts')
    for cut in filter(lambda cut: k.single(*cut), k.small_cuts()[part::2]):
        compare(cut, 'the small cuts of G8h')


# E2. A contracted or unused leaf in the cut formula.

def contracted(stats, part):
    rng = random.Random(SEED+10+part)
    for cut in c12.cuts(rng, c12.pool(rng, DRAWS, .5), COPIED, lambda *cut: not k.single(*cut)):
        old = c.earlier(*cut)
        if not old or max(map(c.links, old)) > 5:
            stats['contracted: beyond the bound'] += 1
            continue
        try:
            # The assertions in inspect_cut compare both criteria with the lists of results.
            seen = probe.inspect_cut(cut)
        except OverflowError:
            stats['contracted: beyond the bound'] += 1
            continue
        stats[f'contracted: same results {seen.agreement}, a common result {seen.contact}'] += 1


# E3 and E4. The time of collection.

def timing(stats, part, parts):
    rng = random.Random(SEED+20+part)
    if part == 0:
        # The contracted cut formula of Example C, where the time does not matter, and `delay`.
        seen = {name: value for name, (value, _, _) in c12.timing_samples()}
        assert seen == {'C': True, 'delay': False}
        stats['timing: named examples of the criterion'] += 2
    # At a literal the time matters only if both inputs have garbage at the cut.
    pool = c12.pool(rng, DRAWS//2, .5)
    single = [(x, i, y, j) for f in pool if h.literal(f) and f > 0 and -f in pool
              for (x, i), (y, j) in product(pool[f][:8], pool[-f][:8]) if c.links(x)+c.links(y) <= CUT]
    for cut in k.small_cuts()[part::parts]+rng.sample(single, min(LITERAL, len(single))):
        s, size = h.encode(*cut), c.links(cut[0])+c.links(cut[2])
        big = not h.literal(cut[0].seq[cut[1]])
        name = 'compound' if big else 'literal'
        early, late = h.results(s, early=True, limit=EARLY), h.results(s, limit=LATE)
        if early is None or late is None:
            stats[f'timing: {name}, beyond the bound'] += 1
            continue
        # The results of late collection are not among the early ones iff the time matters.
        same = all(c.among(t, early) for t in late)
        if not big or size < 4:
            # The criterion of E4 on ranked paths, which reads the two inputs only.
            try:
                assert paths.timing(s.graph, s.cuts, WORDS)[0] == same, cut
                stats[f'timing: {name}, the criterion agrees with the results'] += 1
            except OverflowError:
                stats[f'timing: {name}, paths beyond the bound'] += 1
        if big and cut[0].fibre(cut[1]) and cut[2].fibre(cut[3]):
            # Conjecture 2 has no counterexample here. The row E3 is open.
            assert not same, cut
        stats[f'timing: {name}, the time matters {not same}'] += 1


# F1. Side rules.

def sides(stats, part):
    rng = random.Random(SEED+30+part)
    for _ in range(UNITS//4):
        x, y = e7.sample(rng, SIDE, .2)
        x = e7.weaken(x, rng.choice((e7.P, e7.T, ('&', e7.T, e7.P))), len(x.seq))
        n = len(x.seq)
        if n < 3:
            stats['sides: too few side formulas'] += 1
            continue
        i, j = sorted(rng.sample(range(1, n), 2))
        # Above the cut the rule acts on roots i and j of x, below on roots i-1 and j-1.
        rules = {'weakening': (lambda t, d: e7.weaken(t, e7.Q, i-d)),
                 'disjunction': (lambda t, d: glue(t, i-d, j-d, True))}
        if x.seq[i] == x.seq[j]:
            rules['contraction'] = lambda t, d: glue(t, i-d, j-d, False)
        base = u.outcomes(x, 0, y, 0)
        for name, rule in rules.items():
            above = u.outcomes(rule(x, 0), 0, y, 0)
            below = u.distinct(rule(z, 1) for z in base)
            assert e7.same_classes(above, below), (name, x, y)
            stats[f'sides: {name}, the same values'] += 1


def glue(t, i, j, disj):
    """Join the roots i < j of t at position i, by a contraction or a disjunction."""
    f = ('|', t.seq[i], t.seq[j]) if disj else t.seq[i]
    seq = t.seq[:i]+(f,)+t.seq[i+1:j]+t.seq[j+1:]
    where = [((i, int(r == j)) if disj else (i,)) if r in (i, j) else (r-int(r > j),) for r in range(len(t.seq))]
    return u.route(t, seq, where)


# H1 and H2.

def tokens(stats):
    for n in range(2, 7):
        d = w.pi_n(n)
        out = w.gc(d)
        assert w.cp_iso(d, out)
        for i in range(1, n+1):
            assert w.psi(d, i, n) == n-i+1 and w.psi(out, i, n) == 0
            stats['tokens: levels with the value n-k+1 on πₙ and 0 on its collected form'] += 1


def widths(stats):
    for s in range(2, 7):
        for t in range(3):
            p, q, a, b = w.raw_transposition_pair(s, t)
            assert w.cp_iso(p, q) and w.clq(p, s) and not w.clq(q, s) and not w.cp_iso(a, b)
            stats['widths: pairs that lose a clique of width s'] += 1


# I1. Annals proofs outside the image.

def total(stats, part):
    """Repairs in random orders, for the figure of G8i and for random inputs."""
    rng = random.Random(SEED+40+part)
    log = Counter()
    fork = j8.figure()
    pairs = [(j8.turn(fork, 2), e7.live(dual(fork.seq[2])))] if part == 0 else []
    for kind in ('port', 'context'):
        source = j8.pairs(rng, kind)
        pairs += [next(source) for _ in range(REPAIRS)]
    for x, y in pairs:
        fails = [len(j8.bad(t)) for t in (x, y)]
        ends = [u.distinct(j8.repair(t, rng, log) for _ in range(3)) for t in (x, y)]
        for t, n, out in zip((x, y), fails, ends):
            assert all(j8.bad(z) == [] for z in out)
            # Without a failing root there is nothing to repair.
            assert n or len(out) == 1 and u.isomorphic(out[0], t)
        z = u.eliminate(ends[0][0], 0, ends[1][0], 0)
        j8.annals(z)
        assert not j8.bad(z)
        stats[f"total: {'an input fails the test' if any(fails) else 'both inputs pass'}, a result"] += 1
        stats['total: failing roots'] += sum(fails)


# I2. Unused formulas.

def plain(H, t, f, path, vs):
    """`Plain` in Lean. vs are the vertices of one copy of the formula f at the given path."""
    vs = set(vs)
    if not vs:
        return H(f)
    if u.literal(f) or not isinstance(f, tuple):
        return True
    nb = u.neighbours(t)
    copies = [vs] if f[0] == '|' else list(u.reach(vs, lambda v: nb[v] & vs))
    return all(plain(H, t, f[1+d], path+(d,), {v for v in part if t.site[v][:len(path)+1] == path+(d,)})
               for part in copies for d in (0, 1))


def unused(H, t):
    return all(plain(H, t, f, (z,), t.fibre(z)) for z, f in enumerate(t.seq))


def never(_):
    return False


def whole(stats):
    T, F, P, Q = e7.T, e7.F, e7.P, e7.Q
    # The four examples of LKStarG13WholeDerive.
    top_or = lambda f: e7.disjoin(e7.weaken(e7.truth(), f, 1), 0, 1)
    assert unused(never, e7.axiom(P))
    assert unused(e7.hollow, top_or(F)) and not unused(never, top_or(F))
    assert not unused(e7.hollow, top_or(Q))
    left = e7.tensor(top_or(Q), 0, e7.truth(), 0)
    right = e7.tensor(e7.disjoin(e7.weaken(e7.axiom(Q), T, 0), 0, 1), 0, e7.truth(), 0)
    both = e7.contract(u.disjoint(left, right), 0, 1)
    assert {s[:3] for s in both.site.values() if s[0] == 0} >= {(0, 0, 0), (0, 0, 1)}
    assert not unused(e7.hollow, both)
    stats['whole: named examples'] += 4
    # Closed under cut without Mix, and not with Mix (`Mixed.not_closed`).
    x = u.disjoint(e7.truth(), e7.axiom(P))
    y = e7.weaken(e7.axiom(Q), F)
    assert unused(never, x) and unused(e7.hollow, y)
    assert not any(unused(e7.hollow, z) for z in u.outcomes(x, 0, y, 0))
    stats['whole: cut with Mix, no result passes'] += 1
    rng = random.Random(SEED+50)
    for _ in range(UNITS*4):
        x, y = e7.sample(rng, SIZE, .3)
        fair = all(u.decide(t, full=True, mix=False) and balanced(t) for t in (x, y))
        good = all(unused(e7.hollow, t) for t in (x, y))
        out = u.eliminate(x, 0, y, 0)
        kept = unused(e7.hollow, out)
        assert kept or not (fair and good), (x, y)
        if all(unused(never, t) for t in (x, y)):
            assert unused(never, out)
            stats['whole: nothing is unused in the inputs and in the result'] += 1
        if good:
            stats[f"whole: both inputs pass, {'without Mix' if fair else 'with Mix'}, the result passes {kept}"] += 1
        else:
            stats['whole: an input fails'] += 1


def balanced(t):
    """No Mix: the links and constants, minus one, are the components at conjunctions."""
    n = len(u.colours(t))-1
    nb = u.neighbours(t)

    def count(f, path, vs):
        vs = set(vs)
        if not vs or u.literal(f) or not isinstance(f, tuple):
            return 0
        parts = [vs] if f[0] == '|' else list(u.reach(vs, lambda v: nb[v] & vs))
        return (len(parts) if f[0] == '&' else 0)+sum(
            count(f[1+d], path+(d,), {v for v in p if t.site[v][:len(path)+1] == path+(d,)})
            for p in parts for d in (0, 1))
    return n == sum(count(f, (z,), t.fibre(z)) for z, f in enumerate(t.seq))


# I3. Constants as literals.

EXTRA = 97


def dress(t):
    """⊤ and ⊥ become an extra atom and its negation. A constant gets a spare end at a new last root."""
    def change(f):
        return EXTRA if f == e7.T else -EXTRA if f == e7.F else f if isinstance(f, int) else (
            f[0], change(f[1]), change(f[2]))
    site, mate = dict(t.site), dict(t.mate)
    for v in t.site:
        if v not in t.mate:
            site['spare', v] = (len(t.seq),)
            mate[v], mate['spare', v] = ('spare', v), v
    return t._replace(seq=(*map(change, t.seq), -EXTRA), site=site, mate=mate)


def constants(stats, part):
    rng = random.Random(SEED+60+part)
    done = 0
    while done < UNITS//4:
        f = rng.choice((e7.P, e7.T))
        x, y = e7.prove(rng, f), e7.prove(rng, dual(f) if f == e7.P else e7.F)
        if len(x.site)+len(y.site) > SIZE+2 or not 1 < len(x.seq)+len(y.seq) < 8:
            continue
        done += 1
        a, b = dress(x), dress(y)
        new = h.results(h.encode(a, 0, b, 0), early=True, limit=EARLY)
        if new is None:
            stats['constants: beyond the bound'] += 1
            continue
        m, n = len(x.seq)-1, len(y.seq)-1
        out = []
        for z in new:
            # Forget the spare ends, at the last root of either input.
            spare = {*z.fibre(m), *z.fibre(m+n+1)}
            seq = tuple(t for i, t in enumerate(x.seq[1:]+(None,)+y.seq[1:]) if i != m)
            out.append(z._replace(seq=seq, site={v: (s[0]-int(s[0] > m), *s[1:]) for v, s in z.site.items()
                                                 if v not in spare},
                                  mate={v: r for v, r in z.mate.items() if not {v, r} & spare}))
        same = e7.same_classes(u.distinct(out), u.outcomes(x, 0, y, 0))
        uses = [bool(t.fibre(0)) for t in (x, y)]
        beside = [bool(u.hub(u.restrict(t, {v for v in t.site if not {v, t.mate.get(v, v)} & set(t.fibre(0))})).site)
                  for t in (x, y)]
        assert same == (any(uses) and not any(p and q for p, q in zip(uses, beside))), (x, y)
        stats[f"constants: cut on {'p' if f == e7.P else '⊤'}, the same results {same}"] += 1


JOBS = ([(families, p, 6) for p in range(6)] + [(loops,), (tokens,), (widths,), (whole,)]
        + [(shares, p) for p in range(2)] + [(contracted, p) for p in range(2)]
        + [(timing, p, 4) for p in range(4)] + [(sides, p) for p in range(2)] + [(total, p) for p in range(2)]
        + [(constants, p) for p in range(2)])


def job(n):
    run, *args = JOBS[n]
    stats = Counter()
    run(stats, *args)
    return stats


def suite(workers=4):
    if not __debug__:
        raise RuntimeError('Run without -O so the checks are enabled')
    total = Counter()
    with ProcessPoolExecutor(workers) as run:
        for part in run.map(job, range(len(JOBS))):
            total += part
    return total


if __name__ == '__main__':
    import sys
    sys.stdout.reconfigure(encoding='utf-8')
    print('Seed', SEED, 'jobs', len(JOBS))
    print('Bounds', dict(states=STATES, steps=g.STEPS, growth=GROW, draws=DRAWS, cuts=CUTS, copied=COPIED,
                         links_of_a_cut=CUT, links_first=EARLY, links_last=LATE, literal_cuts=LITERAL, path_links=WORDS,
                         links_of_a_run=RUN, repairs=REPAIRS, cuts_with_units=UNITS, vertices_with_units=SIZE, vertices_beside_a_rule=SIDE))
    for name, n in sorted(suite().items()):
        print(f'  {name}: {n}')
    print('mismatches 0')
