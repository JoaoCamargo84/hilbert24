"""Bounded checks of McKinley's objection for G8i. Run without -O.
Use --trace NAME for one example.

  token      Hughes's ten-token proof and the tests of G6 and G6-MF
  fixtures   the seed-803 compound cuts of check_g8b.py
  controls   Examples A to C of G8b
  partial    residual links with different numbers of copies
  both       compound cut formulas contracted on both sides
  search     all small pairs in the image, compared with G8b
  named      the cuts certified in Lean, and Example 15 of McKinley
  tree       the three-node cut tree of G8c
  basic      every state of McKinley's strategy on the seed-803 cuts
  subnets    two definitions of a subnet
  nets       McKinley's strategy against G8b on small and on larger pairs

docs/classical/propositional/hughes-and-mckinley.md explains the statements and lists what Lean proves.
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations, combinations_with_replacement, permutations, product
import random

if __package__:
    from . import hughes_cut as h, mckinley_cut as m
    from .check_g8a import paired, validate
    from .check_g8b import cases, controls, fan, identity
    from .check_g8c import fixtures as trees
    from .check_g8h import among, annals, earlier, join, links, same, show, tensor
    from .compound_cut import dual
    from .g6_image import recognize_mix
    from .unit_cut import distinct
else:
    import hughes_cut as h
    import mckinley_cut as m
    from check_g8a import paired, validate
    from check_g8b import cases, controls, fan, identity
    from check_g8c import fixtures as trees
    from check_g8h import among, annals, earlier, join, links, same, show, tensor
    from compound_cut import dual
    from g6_image import recognize_mix
    from unit_cut import distinct


SEED = 805
LINKS = 32      # links of a coupling, while the steps are taken in every order
WIDE = 64       # the same for the cuts contracted on both sides
VALID = 7       # links of a proof on which validate runs
STATES = 300    # states of one run of McKinley's strategy
SAMPLE = 1200   # pairs of nets for each cut formula, chosen at random if there are more


def recognize(g):
    """The tests of G6 and G6-MF. validate tries all sets of links, so on large proofs use
    the decomposition of cographs and Lemma 5.2 of Hughes instead."""
    if links(g) <= VALID:
        assert validate(g) is None
    else:
        assert g.site and not h.failing(h.coupling(g))
    ids = {u: i for i, u in enumerate(g.site)}
    return recognize_mix(g.seq, list(g.site.values()), [(ids[u], ids[v]) for u, v in g.edges])


def free(g):
    """Realizable without Mix, with weakening."""
    return recognize(g).weak_and_full_mixfree


def inside(g):
    return recognize(g).image.join_ok


def bound(stats, name, n):
    stats['largest ' + name] = max(stats['largest ' + name], n)


# Part a.

def ten_token():
    return paired([('&', -1, -1), -2, ('&', ('|', 2, 2), ('|', ('&', 1, 2), 3))],
                  [(2, 1, 0, 0), (0, 0), (2, 1, 0, 0), (0, 1), (2, 0, 0), (1,), (2, 0, 1), (1,),
                   (2, 1, 0, 1), (1,)], [(1, 3), (4, 2), (4, 8), (6, 0), (6, 8), (2, 8), (0, 8)])


def token(stats):
    g = ten_token()
    assert validate(g) is None and len(g.site) == 10
    r = recognize(g)
    # JoinOK fails, so G6-MF rejects it as well. Every root is used.
    assert r.image.covers and not r.image.join_ok
    assert not (r.image.lkstar or r.weak_and_full_mixfree or r.lkstar_mixfree)
    stats['ten-token proof outside the image'] += 1


def multiplicities(x, y, g):
    """How often a result has each residual link of an input. None if two links of the
    inputs have the same ends, or if no input has two residual links."""
    out, total = [], []
    shift = len(x.seq)-1
    for p, z in ((x, -1), (y, shift-1)):
        ends = [tuple(sorted((z+p.site[v][0], *p.site[v][1:]) for v in c)) for c in h.couples(p)
                if all(p.site[v][0] for v in c)]
        out.append(ends)
        total += ends
    if len(set(total)) != len(total) or max(map(len, out)) < 2:
        return None
    have = Counter(tuple(sorted(g.site[v] for v in c)) for c in h.couples(g))
    return [[have[e] for e in ends] for ends in out]


def hughes(stats, name, x, y, limit=LINKS):
    """Hughes's results with garbage collected before every step and at the end. All are
    in the image. Compare their classes and the Mix-free ones with G8b."""
    plain = free(x) and free(y)
    stats[f'{name}: cuts'] += 1
    stats[f'{name}: cuts of two Mix-free proofs'] += plain
    bound(stats, 'number of links of an input', max(links(x), links(y)))
    bound(stats, 'depth of a cut formula', depth(x.seq[0]))
    runs = [h.results(h.encode(x, 0, y, 0), early=e, limit=limit) for e in (True, False)]
    if runs == [None, None]:
        stats[f'{name}: both runs beyond the bound, G8b not computed'] += 1
        return None, runs
    old = earlier(x, 0, y, 0)
    assert all(map(inside, old))
    for when, new in zip(('first', 'last'), runs):
        if new is None:
            stats[f'{name}, garbage {when}: beyond the bound'] += 1
            continue
        stats[f'{name}, garbage {when}: results'] += len(new)
        assert all(map(inside, new)), 'a witness for McKinley'
        same_ = same(new, old)
        stats[f'{name}, garbage {when}: classes equal to G8b'] += same_
        stats[f'{name}, garbage {when}: classes different from G8b'] += not same_
        if plain and any(map(free, old)) and not any(map(free, new)):
            stats[f'{name}, garbage {when}: Mix-free cuts where every result needs a Mix, '
                  'and G8b has one without'] += 1
        for g in new:
            parts = multiplicities(x, y, g)
            if parts is None:
                continue
            stats[f'{name}, garbage {when}: results with the copies counted'] += 1
            # Some residual links of one input have more copies than others.
            if any(len(set(ns)) > 1 for ns in parts):
                stats[f'{name}, garbage {when}: results with partial copies'] += 1
    return old, runs


def depth(f):
    return 0 if h.literal(f) else 1+max(map(depth, f[1:]))


def partial(stats):
    """Residual links that are copied differently. The link on 2 stands beside the cut in a
    conjunction and becomes garbage without it, and the link on 3 does not."""
    x = paired([1, ('&', -1, 2), -2, 3, -3], [(0,), (1, 0), (1, 1), (2,), (3,), (4,)], [(1, 2)])
    y = paired([-1, 1], [(1,), (0,)])
    old, runs = hughes(stats, 'partial copies', x, y)
    for gs in runs:
        assert [multiplicities(x, y, g)[0] for g in gs] == [[1, 2]] and not among(gs[0], old)
    for f in FORMULAS:
        a, b = f[1:]
        # The conjunction beside a residual link, and another residual link.
        x = paired([('&', -a, -b), a, ('&', b, 4), -4, 5, -5],
                   [(0, 0), (1,), (0, 1), (2, 0), (2, 1), (3,), (4,), (5,)], [(0, 2), (3, 4)])
        y = paired([f, -a, -b, 6, -6], [(0, 0), (1,), (0, 1), (2,), (3,), (4,)])
        hughes(stats, 'partial copies', x, y, WIDE)
        hughes(stats, 'partial copies', y, x, WIDE)


def fixtures(stats, part, parts):
    for i, (x, y, _) in enumerate(cases()):
        if i % parts == part:
            for a, b in ((x, y), (y, x)):
                hughes(stats, 'seed 803', a, b)


def examples_g8b():
    (a, b, _), _, (c, d, _), (e, f, _), _ = controls()
    return a, b, c, d, e, f


def control(stats):
    a, b, c, d, e, f = examples_g8b()
    # Example A. G8b loses the root for -q, and so does every result of Hughes.
    old, runs = hughes(stats, 'Examples A to C', a, b)
    assert all(not recognize(g).image.covers for g in old)
    assert all(not recognize(g).image.covers for gs in runs for g in gs)
    # Example B. The target has no conjunction, and every result has two links or more.
    old, runs = hughes(stats, 'Examples A to C', c, d)
    assert free(c) and free(d) and not any(map(free, old))
    assert not any(free(g) for gs in runs for g in gs or ())
    # Example C. The two witnesses stay linked by the tensor of the context.
    old, runs = hughes(stats, 'Examples A to C', e, f)


def contracted(f):
    """Two witnesses of f, joined by a conjunction of the context."""
    a = fan(f)
    return join(tensor(a, 1, a, 1), 0, len(a.seq), f, (), ())


def both(stats):
    """The disjunction is contracted at one leaf, at both, or as a whole."""
    for f in FORMULAS:
        y = contracted(dual(f))
        for x in (paired([f, ('&', -f[1], -f[1])], [(0, 0), (1, 0), (0, 0), (1, 1)], [(1, 3)]),
                  paired([f, ('&', -f[1], -f[2])], [(0, 0), (1, 0), (0, 1), (1, 1)], [(1, 3)]),
                  contracted(f)):
            assert recognize(x).image.lkstar and recognize(y).image.lkstar
            hughes(stats, 'contracted on both sides', x, y, WIDE)
            hughes(stats, 'contracted on both sides', y, x, WIDE)


FORMULAS = ('|', 1, 2), ('|', 1, 1), ('|', 1, -1)


def family(root, beside, ks, ns, keep):
    return [g for n in ns for rest in combinations_with_replacement(beside, n) for k in ks
            for g in annals([root, *rest], k) if keep(g)]


def search(stats, which, part, parts):
    """The disjunction has at most two links and two roots beside it, the conjunction has at
    most three links and two roots. Contexts have literals and, for a disjunction with one
    link, one conjunction."""
    f = FORMULAS[which]
    atoms = sorted({s*abs(a) for a in f[1:] for s in (1, -1)})
    good = lambda g: recognize(g).image.join_ok
    xs = family(f, atoms, (1, 2), (0, 1), good) + family(f, [('&', -1, -1)], (2,), (1,), good)
    ys = family(dual(f), atoms, (1, 2), (0, 1, 2), good)
    ys += family(dual(f), atoms, (3,), (2,), lambda g: good(g) and free(g))
    for i, (x, y) in enumerate(product(xs, ys)):
        if i % parts == part:
            hughes(stats, 'small pairs', x, y)


# Part b.

def side(s, q):
    """Two links on s below a conjunction with q. The port has both ends."""
    return paired([-s, ('&', ('&', s, s), q), -q],
                  [(0,), (1, 0, 0), (0,), (1, 0, 1), (1, 1), (2,)], [(1, 3), (1, 4), (3, 4)])


def grid(s):
    return paired([s, ('&', -s, -s)], [(0,), (1, 0), (0,), (1, 1)], [(1, 3)])


def example_15():
    x = paired([('&', ('&', ('|', 1, 1), 2), 1), -1, ('&', -2, -2)],
               [(0, 0, 0, 1), (1,), (0, 0, 0, 0), (1,), (0, 1), (1,), (0, 0, 1), (2, 1),
                (0, 0, 1), (2, 0)],
               [(7, 9), (0, 6), (2, 8), (0, 4), (6, 4), (2, 4), (8, 4)])
    y = paired([('|', ('|', ('&', -1, -1), -2), -1), ('&', ('|', 1, 1), ('&', 2, 1))],
               [(1, 0, 0), (0, 0, 0, 0), (1, 0, 1), (0, 0, 0, 1), (1, 1, 0), (0, 0, 1),
                (1, 1, 1), (0, 1)], [(1, 3), (4, 6), (0, 4), (0, 6), (2, 4), (2, 6)])
    want = paired([-1, ('&', -2, -2), ('&', ('|', 1, 1), ('&', 2, 1))],
                  [(2, 0, 1), (0,), (2, 0, 0), (0,), (2, 1, 1), (0,), (2, 1, 0), (1, 1),
                   (2, 1, 0), (1, 0)],
                  [(7, 9), (4, 6), (4, 8)] + list(product((0, 2), (4, 6, 8))))
    return x, y, want


def correct(s):
    assert m.Graph(s).acyclic()


def strategy(x, y, check=correct, limit=STATES):
    out = m.normal_forms(m.start(x, 0, y, 0), check, limit)
    if out is None:
        return None
    assert all(map(inside, out))
    return distinct(out)


NAMED = {'smaller': (side(1, 3), side(-1, 2)), 'grid': (grid(1), grid(-1)),
         'example-15': example_15()[:2]}


def named(stats):
    x, y = NAMED['smaller']
    assert all(recognize(g).lkstar_mixfree and links(g) == 3 for g in (x, y))
    new, old = strategy(x, y), earlier(x, 0, y, 0)
    anyway = distinct(m.all_forms(m.start(x, 0, y, 0), correct))
    assert [links(g) for g in new] == [6] and [links(g) for g in old] == [7, 7]
    assert all(recognize(g).lkstar_mixfree for g in new+old)
    assert not among(new[0], old) and sum(among(g, old) for g in anyway) == 1
    assert same(h.results(h.encode(x, 0, y, 0), early=True), old)
    # In the contracted example of G8a one orientation is out of reach.
    x, y = NAMED['grid']
    new, old = strategy(x, y), earlier(x, 0, y, 0)
    anyway = distinct(m.all_forms(m.start(x, 0, y, 0), correct))
    assert len(new) == 1 and len(old) == 2 and same(new, anyway) and among(new[0], old)
    example(stats)


def example(stats):
    """The steps of Example 15. The set that McKinley copies on page 44 is not a subnet, and
    the net on page 45 is not AC-correct. The strategy copies the wire z as well."""
    x, y, want = example_15()
    assert recognize(x).lkstar_mixfree and recognize(y).lkstar_mixfree
    s = m.logical(m.start(x, 0, y, 0), 0)
    s = m.logical(s, next(i for i, c in enumerate(s.cuts) if h.literal(c[0])))
    correct(s)
    (cut,), g = s.cuts, m.Graph(s)
    _, l, r = m.positive(cut)
    root = g.place['cut', 0, int(m.positive(cut) == cut)]
    shaded, kingdom = m.wires(r), g.kingdom(root)
    assert len(l[1]) == 2 and shaded < kingdom and len(kingdom-shaded) == 1
    assert g.outside(root, shaded) is not None and comes_back(g, shaded)
    page_45 = m.contract(s, 0, 0, shaded)
    assert not m.Graph(page_45).acyclic()
    correct(m.contract(s, 0, 0, kingdom))
    # The same steps from the incorrect net lead to the printed result.
    t = page_45
    while t.cuts:
        t = next(iter(m.moves(t, 0)))
    assert among(want, [m.proof(t)]) and links(want) == 5
    new, old = strategy(x, y, limit=20*STATES), earlier(x, 0, y, 0)
    assert [links(g) for g in new] == [6] and same(new, old) and not among(want, old)
    assert all(h.results(h.encode(x, 0, y, 0), early=e, limit=WIDE) is None for e in (True, False))
    stats['Example 15: the strategy gives the one class of G8b, not the printed net'] += 1


def net(t):
    """The nets of a cut tree with all cuts. The roots are the external ones, in order."""
    parts = [m.forest(g, i) for i, g in enumerate(t.proofs)]
    at = lambda p: parts[p[0]].roots[p[1]]
    return m.State(tuple(t.formulas[p] for p in t.external), tuple(map(at, t.external)),
                   tuple((t.formulas[a], at(a), at(b)) for a, b in t.cuts.values()))


def tree(stats):
    t, = (t for name, t in trees() if name == 'order')
    s = net(t)
    new = distinct(m.normal_forms(s, correct))
    anyway = distinct(m.all_forms(s, correct))
    classes = {}
    for order in permutations(t.cuts):
        classes[order] = distinct([
            t.run(order, choices, random.Random(SEED), Counter())[0]
            for choices in product(((0, 0), (1, 0)), repeat=len(order))])
    assert {k: len(v) for k, v in classes.items()} == {('e', 'f'): 4, ('f', 'e'): 2}
    assert len(new) == 1 and same(new, anyway)
    assert all(among(new[0], v) for v in classes.values())
    stats['G8c tree: the strategy gives one class, reached by both orders'] += 1


def basic(stats):
    for i, (x, y, _) in enumerate(cases()):
        if not x.fibre(0) or not y.fibre(0):
            stats['seed 803, McKinley: a port is unused'] += 1
            continue

        def check(s):
            correct(s)
            stats['correct nets with cuts'] += 1
        new = strategy(x, y, check)
        if new is None:
            stats['seed 803, McKinley: beyond the bound'] += 1
            continue
        compare(stats, 'seed 803, McKinley', x, y, new)


def compare(stats, name, x, y, new):
    old = earlier(x, 0, y, 0)
    a, b = all(among(g, old) for g in new), all(among(g, new) for g in old)
    part = ('the same classes as G8b' if a and b else 'fewer classes than G8b' if a
            else 'more classes than G8b' if b else 'classes missing on both sides')
    stats[f'{name}: {part}'] += 1
    big = 'largest number of classes of McKinley\'s strategy'
    stats[big] = max(stats[big], len(new))
    if free(x) and free(y):
        stats[f'{name}, Mix-free inputs: {part}'] += 1
    # A single positive witness never needs a contraction: this is one orientation of G8a.
    if h.literal(x.seq[0]):
        k, other = (0, y) if x.seq[0] < 0 else (1, x)
        if len((x, y)[k].fibre(0)) == 1:
            one, = new
            assert among(one, [h.number(orientation(x, y, k))])
            stats['one yanking, equal to one orientation of G8a'] += 1


def orientation(x, y, k):
    """The orientation of G8a with one copy of the other proof per positive wire."""
    if __package__:
        from .atomic_cut import cut
    else:
        from atomic_cut import cut
    return cut(x, 0, y, 0, copy=1-k)


# Subnets.

def comes_back(g, ws):
    """The definition in Lean: an alternating path through different tensors that are not
    inside ws starts and ends in ws and has no other wire there."""
    tensors = [(g.wires[n], [tokens(g, c) for c in g.down[n]]) for n in g.kind
               if g.kind[n] in ('pair', 'cut') and not g.wires[n] <= ws]

    def walk(u, used):
        for i, (_, arms) in enumerate(tensors):
            if i in used:
                continue
            for a, b in (arms, arms[::-1]):
                if u in a:
                    for v in b:
                        if v[0] in ws or walk((v[0], not v[1]), used | {i}):
                            return True
        return False
    return any(walk((w, p), frozenset()) for w in ws for p in (True, False))


def tokens(g, n):
    todo, out = [n], set()
    names = {k: u for u, k in g.ends.items()}
    while todo:
        k = todo.pop()
        if k in names:
            out.add(names[k])
        todo += g.down[k]
    return out


def subnets(stats):
    pairs = [NAMED['smaller'], NAMED['grid'], (fan(('|', 1, 2)), fan(('&', -1, -2))),
             (side(1, 3), grid(1)), (grid(-1), side(-1, 2))]
    for x, y in pairs:
        def check(s):
            for i in range(len(s.cuts)):
                f, l, r = m.positive(s.cuts[i])
                g = m.Graph(s)
                c = int(m.positive(s.cuts[i]) != s.cuts[i])
                root, avoid = g.place['cut', i, 1-c], m.wires(l)
                base = g.wires[root]
                spare = [w for w, p in g.ends if p and w not in base and w not in avoid]
                for n in range(len(spare)+1):
                    for more in combinations(spare, n):
                        ws = base | set(more)
                        old = g.outside(root, ws) is None
                        # Both forbid a path that comes back. A set with a whole witness only
                        # in part has more roots.
                        assert old == (not comes_back(g, ws))
                        stats['sets of wires tested as subnets'] += 1
                        stats['subnets'] += old
        m.all_forms(m.start(x, 0, y, 0), check)


JOBS_NETS = [
    (1, [1, -1, ('&', 1, 1), ('&', 1, -1), ('&', -1, -1), 2, -2, ('&', 1, 2)], (1, 2), (1, 2), None),
    (('|', 1, 2), [1, -1, 2, -2, ('&', -1, -2)], (1, 2), (1, 2), None),
    (('|', 1, -1), [1, -1, ('&', 1, -1)], (1, 2), (1, 2), None),
    (('|', 1, 1), [1, -1, ('&', -1, -1)], (1, 2), (1, 2), None),
    (1, [1, -1, 2, -2, ('&', -1, 2)], (2, 3), (1, 2), SAMPLE),
    (1, [-1, ('&', -1, -1)], (2, 3), (1, 2), SAMPLE),
    (('|', 1, 2), [1, -1, 2, -2, ('&', -1, 2)], (1, 2, 3), (1, 2), SAMPLE),
    (('|', 1, 1), [1, -1, ('&', -1, -1)], (1, 2, 3), (1, 2), SAMPLE)]


def nets(stats, which):
    f, beside, ks, ns, sample = JOBS_NETS[which]
    good = lambda g: g.fibre(0) and recognize(g).image.lkstar
    whole = list(product(family(f, beside, ks, ns, good), family(dual(f), beside, ks, ns, good)))
    name = 'all small nets' if sample is None else 'larger nets'
    if sample and len(whole) > sample:
        stats[f'{name}: pairs not tested'] += len(whole)-sample
        whole = random.Random(SEED).sample(whole, sample)
    for x, y in whole:
        new = strategy(x, y)
        if new is None:
            stats[f'{name}: beyond the bound'] += 1
            continue
        compare(stats, name, x, y, new)


JOBS = [(token,), (control,), (both,), (partial,), (named,), (tree,), (basic,), (subnets,)] + [
    (fixtures, k, 4) for k in range(4)] + [
    (search, i, k, 3) for i in range(3) for k in range(3)] + [
    (nets, i) for i in range(len(JOBS_NETS))]


def job(k):
    run, *args = JOBS[k]
    stats = Counter()
    run(stats, *args)
    return stats


def suite(workers=4):
    total = Counter()
    with ProcessPoolExecutor(workers) as pool:
        for part in pool.map(job, reversed(range(len(JOBS)))):
            for k, n in part.items():
                total[k] = max(total[k], n) if k.startswith('largest') else total[k]+n
    print('Seed', SEED, 'jobs', len(JOBS))
    for k, n in sorted(total.items()):
        print(f'  {k}: {n}')
    print('mismatches 0')
    return total


def trace(name):
    x, y = NAMED[name]
    early, late = (h.results(h.encode(x, 0, y, 0), early=e, limit=LINKS) for e in (True, False))
    for title, gs in (('left', [x]), ('right', [y]), ("McKinley's strategy", strategy(x, y)),
                      ('G8b', earlier(x, 0, y, 0)), ('Hughes, garbage first', early),
                      ('Hughes, garbage last', late)):
        print(title, *([] if gs is not None else ['beyond the bound']))
        for g in gs or ():
            print(show(h.number(g)))


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--trace', choices=NAMED, help='print all results of one example')
    args = parser.parse_args()
    if args.trace:
        trace(args.trace)
    else:
        suite()


if __name__ == '__main__':
    assert __debug__, 'Run without -O'
    main()
