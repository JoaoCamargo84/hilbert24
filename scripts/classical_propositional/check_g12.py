"""Experiments for G12 and regressions for the input criteria. Run without -O.

  identity    a5: the identity cut on 1 | 2, every run with early and with late collection
  one_sided   a5: a cut formula with a leaf that only one input uses has a tight run
  tight       a5: random runs on random Mix-free cuts with a compound cut formula
  largest     a5: the largest late and early results of the 308 small cuts of G8k
  timing      a6: ranked input paths on Example C and delay
  probes      a3, a4: root tests on all 308 small cuts and the five named examples
  contracted  a3, a4: agreement and contact if the cut formula is contracted or has an unused leaf

A run is *tight* if early and late collection give the same result. The early state embeds
into the late one, so the early result is a lifting part of the late state and lies in its hub.
Hence a run is tight iff both results have the same number of links. OPEN_QUESTIONS.md §1 explains why
tight runs matter for a5. Nothing here is used in a proof.
"""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from itertools import product
import random

if __package__:
    from . import check_g8h as c, check_g8k as k, hughes_cut as h
    from .check_g8a import paired
    from .compound_cut import dual, hub
else:
    import check_g8h as c
    import check_g8k as k
    import hughes_cut as h
    from check_g8a import paired
    from compound_cut import dual, hub


SEED = 1207
RUNS = 8         # random runs of one cut
LINKS = 60       # links of the late state in a random run
DRAWS = 1500     # random proofs in one job of `tight`
PAIRS = 4000     # random cuts in one job of `contracted`
CUT = 6          # links of both inputs of a random cut
EARLY = 48       # links of a state while garbage is collected first
LATE = 32        # the same if it is collected last


# Single runs.

def moves(s):
    return [(z, side) for z in s.cuts
            for side in ((0, 1) if h.literal(s.graph.seq[z][1]) else (None,))]


def apply(s, z, side):
    """The reduction of cut z, as in hughes_cut.reductions."""
    rest = [d for d in s.cuts if d != z]
    if side is None:
        cuts = tuple(sorted([z, z+1] + [d+int(d > z) for d in rest]))
        return h.State(h.number(h.compound(s.graph, z)), cuts)
    return h.State(h.number(h.literal_cut(s.graph, z, side)), tuple(d-int(d > z) for d in rest))


def both(s, steps):
    """The links of the late and of the early result of one run."""
    late, early = s, s._replace(graph=h.number(hub(s.graph)))
    for z, side in steps:
        late, early = apply(late, z, side), apply(early, z, side)
        early = early._replace(graph=h.number(hub(early.graph)))
    assert not late.cuts
    return c.links(hub(late.graph)), c.links(hub(early.graph))


def runs(s):
    """Every run, as a list of moves."""
    if not s.cuts:
        yield []
        return
    for z, side in moves(s):
        for rest in runs(apply(s, z, side)):
            yield [(z, side)] + rest


def random_run(s, rng, bound):
    """The moves of a random run, or None if the late state exceeds the bound."""
    steps = []
    while s.cuts:
        if c.links(s.graph) > bound:
            return None
        steps.append(rng.choice(moves(s)))
        s = apply(s, *steps[-1])
    return steps


def touched(g, z):
    return frozenset(g.site[u][1:] for u in g.fibre(z))


def two_sided(x, i, y, j):
    """Every leaf of the cut formula that one input uses is used by both."""
    return touched(x, i) == touched(y, j)


# The experiments.

def identity(stats):
    """1 | 2 against its dual, both inputs the identity."""
    x = paired([('&', -1, -2), ('|', 1, 2)], [(0, 0), (1, 0), (0, 1), (1, 1)], [(0, 2)])
    y = paired([('|', 1, 2), ('&', -1, -2)], [(0, 0), (1, 0), (0, 1), (1, 1)], [(1, 3)])
    s = h.encode(x, 1, y, 1)
    found = Counter(both(s, r) for r in runs(s))
    # Every run: the early result is the identity, the late one has 3 or 4 links.
    assert found == {(3, 2): 4, (4, 2): 4}, found
    stats['identity: runs, (late, early) links 3 and 2'] += found[3, 2]
    stats['identity: runs, (late, early) links 4 and 2'] += found[4, 2]


def one_sided(stats):
    """1 | 2, where the first input uses only the leaf 2. Some run is tight, and another run
    of the same input has a larger late result."""
    x = paired([-2, ('|', 1, 2)], [(0,), (1, 1)])
    y = paired([1, 2, ('&', -1, -2)], [(0,), (2, 0), (1,), (2, 1)], [(1, 3)])
    s = h.encode(x, 1, y, 2)
    found = [both(s, r) for r in runs(s)]
    tight = [late for late, early in found if late == early]
    assert tight and max(late for late, _ in found) > max(tight), found
    stats['one sided: runs'] += len(found)
    stats['one sided: tight runs'] += len(tight)


def pool(rng, draws, weak):
    """Random Mix-free proofs from check_g8k.grow, by the formulas of their roots."""
    roots = {}
    for _ in range(draws):
        g = k.grow(rng, rng.randrange(1, 4), weak)
        for i in c.occurrences(g):
            roots.setdefault(g.seq[i], []).append((g, i))
    return roots


def cuts(rng, roots, n, keep):
    """n random cuts on compound formulas, the disjunction first, with at most CUT links."""
    forms = [f for f in roots if not h.literal(f) and f[0] == '|' and dual(f) in roots]
    found, tries = [], 0
    while len(found) < n and tries < 50*n:
        tries += 1
        f = rng.choice(forms)
        (x, i), (y, j) = rng.choice(roots[f]), rng.choice(roots[dual(f)])
        if c.links(x)+c.links(y) <= CUT and keep(x, i, y, j):
            found.append((x, i, y, j))
    return found


def tight(stats, part):
    rng = random.Random(SEED+part)
    roots = pool(rng, DRAWS, .3)
    for cut in cuts(rng, roots, 300, two_sided)+cuts(rng, roots, 100, lambda *cut: not two_sided(*cut)):
        s = h.encode(*cut)
        kind = 'two-sided' if two_sided(*cut) else 'a leaf used by one input'
        for _ in range(RUNS):
            steps = random_run(s, rng, LINKS)
            if steps is None:
                stats['tight: runs beyond the bound'] += 1
                continue
            late, early = both(s, steps)
            assert early <= late
            stats[f'tight: {kind}, runs'] += 1
            stats[f'tight: {kind}, tight runs'] += late == early
    # Conjecture of OPEN_QUESTIONS.md §1: a two-sided input has no tight run.
    assert stats['tight: two-sided, tight runs'] == 0


def largest(stats, part, parts):
    """The largest late result has more links than every early one."""
    for cut in k.small_cuts()[part::parts]:
        s = h.encode(*cut)
        early = h.results(s, early=True, limit=EARLY)
        late = h.results(s, limit=LATE)
        if late is None:
            stats['largest: late results beyond the bound'] += 1
            continue
        a, b = max(map(c.links, late)), max(map(c.links, early))
        assert a > b, cut
        stats['largest: cuts, late larger'] += 1


def components(g, z):
    """For each conjunction of root z, the number of components of the tokens above it, where
    tokens are joined by the edges of g. Weakened or unused leaves are allowed."""
    at = {u: g.site[u][1:] for u in g.fibre(z)}
    nb = {u: set() for u in at}
    for e in g.edges:
        a, b = tuple(e)
        if a in at and b in at:
            nb[a].add(b)
            nb[b].add(a)
    out = []

    def go(f, p):
        if h.literal(f):
            return
        if f[0] == '&':
            left, n = {u for u in at if at[u][:len(p)] == p}, 0
            while left:
                todo, n = [left.pop()], n+1
                while todo:
                    for v in nb[todo.pop()]:
                        if v in left:
                            left.discard(v)
                            todo.append(v)
            out.append(n)
        go(f[1], p+(0,))
        go(f[2], p+(1,))
    go(g.seq[z], ())
    return out


def mix_number(g):
    """Links minus one minus the components at conjunctions, the number of Mix rules of a
    Mix-free proof with weakening (`joins` in Lean)."""
    return c.links(g)-1-sum(sum(components(g, z)) for z in range(len(g.seq)))


def contracted(stats, part):
    """Cuts whose formula some input contracts or leaves unused at a leaf."""
    rng = random.Random(2*SEED+part)
    roots = pool(rng, DRAWS, .5)
    for cut in cuts(rng, roots, PAIRS, lambda *cut: not k.single(*cut)):
        s, old = h.encode(*cut), c.earlier(*cut)
        new = h.results(s, early=True, limit=EARLY)
        if new is None:
            stats['contracted: early results beyond the bound'] += 1
            continue
        good = [c.among(g, old) for g in new]
        cover = all(c.among(g, new) for g in old)
        verdict = 'agreement' if all(good) and cover else 'contact only' if any(good) else 'no contact'
        stats[f'contracted: {verdict}'] += 1
        # Without Mix in the early results they need not be results of G8b (OPEN_QUESTIONS.md §1).
        if not any(map(mix_number, new)):
            stats[f'contracted: no early result needs Mix, {verdict}'] += 1


def timing_samples():
    if __package__:
        from . import check_g8b as b
        from .g12_paths import timing
    else:
        import check_g8b as b
        from g12_paths import timing
    x, y, _ = list(b.controls())[3]
    delay = paired([('|', 1, -1)], [(0, 0), (0, 1)]), b.fan(('&', -1, 1))
    for name, (x, y) in [('C', (x, y)), ('delay', delay)]:
        s = h.encode(x, 0, y, 0)
        yield name, timing(s.graph, s.cuts)


def insensitive(stats):
    for name, (value, ranked, full) in timing_samples():
        if name == 'C':
            assert value and ranked == full == Counter({14: 2, 18: 2, 26: 2, 32: 2})
        else:
            assert not value and ranked == Counter({1: 8, 2: 8}) and full == Counter({1: 8})
        stats[f'timing: {name}, ranked words'] += sum(ranked.values())
        stats[f'timing: {name}, full words'] += sum(full.values())


def probes(stats):
    if __package__:
        from .g12_probes import inspect_cut, named
    else:
        from g12_probes import inspect_cut, named
    outcomes = Counter()
    for cut in k.small_cuts():
        out = inspect_cut(cut)
        outcomes[out.agreement, out.contact] += 1
        stats['probes: full sample orders'] += len(out.weights)
    assert outcomes == {(True, True): 264, (False, True): 12, (False, False): 32}
    assert stats['probes: full sample orders'] == 2912
    for (a, b), count in outcomes.items():
        stats[f'probes: agreement {a}, contact {b}'] = count
    tests = dict(named())
    assert {n: (x.agreement, x.contact, set(x.weights)) for n, x in tests.items()} == {
        'identity': (True, True, {2}), 'context': (False, False, {3}),
        'twice': (False, True, {2, 4}), 'Gap.cut': (False, True, {2, 16}),
        'Gap.lost': (False, False, {3})}
    for n, x in tests.items():
        stats[f'probes: {n}, orders tested'] += len(x.weights)


JOBS = [(probes,), (identity,), (one_sided,), (insensitive,)] + [(tight, p) for p in range(4)] + [
    (largest, p, 4) for p in range(4)] + [(contracted, p) for p in range(4)]


def job(n):
    run, *args = JOBS[n]
    stats = Counter()
    run(stats, *args)
    return stats


def suite(workers=4):
    total = Counter()
    with ProcessPoolExecutor(workers) as ex:
        for part in ex.map(job, range(len(JOBS))):
            total += part
    print('Seed', SEED, 'jobs', len(JOBS))
    print('Bounds', dict(runs=RUNS, links_of_a_run=LINKS, draws=DRAWS, pairs=PAIRS,
                         links_of_a_cut=CUT, links_first=EARLY, links_last=LATE))
    for key, n in sorted(total.items()):
        print(f'  {key}: {n}')
    assert total['tight: two-sided, runs'] == 3810 and total['tight: two-sided, tight runs'] == 0
    assert total['tight: a leaf used by one input, tight runs'] == 526
    assert total['largest: cuts, late larger'] == 300
    assert [total[f'contracted: {v}'] for v in ('agreement', 'contact only', 'no contact')] == [15698, 114, 188]
    print('mismatches 0')
    return total


if __name__ == '__main__':
    assert __debug__, 'Run without -O'
    suite()
