"""Finite checks for G10 (docs/classical/propositional/experiments.md).

Run from the repository root:  python -B scripts/classical_propositional/check_g10.py

The statements are theorems in Lean. These runs test the definitions on small inputs, with
programs that share no code with Lean.

* quotient: over each small sequent the classes of LK* derivations under the G4/G7 moves
  correspond one to one to the Hughes proofs that pass the tests. The Hughes proofs are
  enumerated without derivations.
* validity: truth tables against the existence of a Hughes proof, with units, and against
  the proof search of LKStarG10Correct.lean, without units.
* swap: exchanging two equal formulas of a sequent changes classes.
* orders: four classes and two classes for the two orders of the tree of G8c.

Bounds are printed with each run. A Hughes proof with more vertices than the bound is not seen.
"""
from collections import Counter
from itertools import permutations, product
import random

if __package__:
    from . import check_g7 as g7, check_g7c as graphs, lk_weak as w, lkstar as lk
    from .check_g6mf import recognize_hub
    from .g7c_image import recognize
else:
    import check_g7 as g7
    import check_g7c as graphs
    import lk_weak as w
    import lkstar as lk
    from check_g6mf import recognize_hub
    from g7c_image import recognize

T, F = g7.T, g7.F
check = g7.check


def atoms(a):
    if isinstance(a, tuple):
        return atoms(a[1]) | atoms(a[2])
    return {abs(a)} if isinstance(a, int) else set()


def value(a, f):
    if isinstance(a, tuple):
        l, r = value(a[1], f), value(a[2], f)
        return (l and r) if a[0] == '&' else (l or r)
    if a in (T, F):
        return a == T
    return f[a] if a > 0 else not f[-a]


def valid(seq):
    names = sorted(set().union(*map(atoms, seq))) if seq else []
    return all(any(value(a, dict(zip(names, bits))) for a in seq)
               for bits in product((False, True), repeat=len(names)))


# ----------------------------------------------------------------- quotient

def hughes(seq, size, inputs=None):
    """All classes of Hughes proofs with at most size vertices, and their tests."""
    target, out = g7.graph_of(seq), {}
    for data in graphs.graph_inputs(target, size):
        key = g7.cp_key(data)
        if key in out:
            continue
        try:
            g7.validate(target, data)
        except AssertionError:
            continue
        out[key] = recognize(seq, data)
        if inputs is not None:
            inputs[key] = data
    return out


def quotient(seq, size, bound, stats):
    ctx = tuple(((i,), a) for i, a in enumerate(seq))
    ps = [p for k in range(bound+1) for p in g7.derive(ctx, k)]
    g7.derive.cache_clear()
    keys = [g7.cp_key(g7.drawing(p)) for p in ps]
    parts = lk.components(len(ps), lk.move_graph(ps))
    # The kernel: both partitions of the derivations are the same.
    check(lk.disagreements(keys, parts) == (0, None), 'kernel', seq)
    inputs = {}
    known = hughes(seq, size, inputs)
    good = {k for k, r in known.items() if r.accepted}
    small = {k for k in keys if len([x for c in k[0] for x in c]) <= size}
    check(small <= good, 'image', seq)
    for k in good - small:
        # The inverse map gives a derivation of this class, with more contractions.
        check(graphs.verify(seq, inputs[k])[1] > bound, 'inverse', seq, k)
    stats['sequents'] += 1
    stats['derivations'] += len(ps)
    stats['classes of derivations'] += len(set(parts))
    stats['Hughes classes'] += len(known)
    stats['accepted'] += len(good)
    stats['accepted, above the contraction bound'] += len(good - small)
    stats['rejected'] += len(known) - len(good)
    return known


# ----------------------------------------------------------------- validity

def units(leaves, size, stats):
    for seq in g7.sequents(leaves):
        found = hughes(seq, size)
        v = valid(seq)
        check(not found or v, 'soundness', seq)
        check(bool(found) or not v, 'completeness', seq)
        star = any(r.accepted for r in found.values())
        weak = any(r.join_ok and r.unit_ok for r in found.values())
        check(weak == v, 'LK*W', seq)
        if len(seq) == 1:
            check(star == v, 'one formula', seq)
        stats['valid' if v else 'not valid'] += 1
        stats['valid, no LK* proof found'] += v and not star


def search(ctx, fresh):
    """The search of `search` in Lean. ctx maps names to formulas. No Mix and no cut."""
    x = next((x for x, a in ctx.items() if isinstance(a, tuple)), None)
    if x is None:
        for x, a in ctx.items():
            for y, b in ctx.items():
                if a > 0 and b == -a:
                    d = ('ax', x, y, formula(a))
                    for z, c in ctx.items():
                        if z not in (x, y):
                            d = ('W', z, formula(c), d)
                    return d
        return None
    op, a, b = ctx[x]
    rest = {y: c for y, c in ctx.items() if y != x}
    i, j = fresh(), fresh()
    if op == '|':
        d = search({i: a, j: b, **rest}, fresh)
        return d and ('or2', x, i, j, d)
    copies = [{y: fresh() for y in rest} for _ in range(2)]
    ds = [search({k: c, **{m[y]: rest[y] for y in rest}}, fresh)
          for k, c, m in zip((i, j), (a, b), copies)]
    if None in ds:
        return None
    d = ('and', x, i, ds[0], j, ds[1])
    for y in rest:
        d = ('C', y, copies[0][y], copies[1][y], d)
    return d


def formula(a):
    if isinstance(a, tuple):
        return ('and' if a[0] == '&' else 'or', formula(a[1]), formula(a[2]))
    return w.lit(abs(a), a > 0)


def searched(leaves, stats):
    for seq in lk.sequents(leaves, 2):
        d = search(dict(enumerate(seq)), w.Fresh('g10'))
        v = valid(seq)
        check((d is not None) == v, 'search', seq)
        stats['valid' if v else 'not valid'] += 1
        if d is None:
            continue
        check(w.conclusion(d) == {i: formula(a) for i, a in enumerate(seq)}, 'conclusion', seq)
        check(w.count_rule(d, 'mix') == 0, 'Mix', seq)
        r = recognize_hub(d)
        check(r.image.join_ok and r.weak_and_full_mixfree, 'image', seq)


# ----------------------------------------------------------------- examples

def swap(stats):
    """The exchange of the outer occurrences of 1, -1, 1 is an automorphism of the target."""
    seq = (1, -1, 1)
    exchange = {(0,): (2,), (1,): (1,), (2,): (0,)}
    labels, links = g7.graph_of(seq)
    check({exchange[x]: a for x, a in labels.items()} == labels and not links, 'automorphism')
    for key in hughes(seq, 4):
        sites = {}
        for i, c in enumerate(key[0]):
            sites.update({(i, j): x for j, x in enumerate(c)})
        data = (sites, tuple(tuple((i, j) for j in range(len(c))) for i, c in enumerate(key[0])),
                set())
        moved = ({v: exchange[x] for v, x in sites.items()}, data[1], data[2])
        g7.validate((labels, links), moved)
        stats['fixed' if g7.cp_key(moved) == g7.cp_key(data) else 'changed'] += 1


def separations():
    """The sequents and graphs of LKStarG10Examples.lean."""
    found = hughes((T, F), 4)
    check(found and not any(r.covers for r in found.values()), 'top, bottom')
    check(not hughes((F,), 4) and not hughes((), 4), 'bottom and the empty sequent')
    check(any(r.join_ok and r.unit_ok for r in found.values()), 'top, bottom in LK*W')
    double = [r for r in hughes((T,), 2).values() if r.singles == 2]
    check(len(double) == 1 and double[0].join_ok and not double[0].unit_ok, 'two truths')


def orders():
    if __package__:
        from . import check_g8e as cut
    else:
        import check_g8e as cut
    rng, d = random.Random(10), dict(cut.fixtures())['order']
    pages = [cut.freshen(p, v) for v, p in enumerate(
        (cut.order_left(), cut.two(-1, 3), cut.two(-1, 4)))]
    out = {}
    for order in permutations(d.cuts):
        options = [cut.OPTIONS if not isinstance(d.formulas[d.cuts[e][0]], int)
                   else [(0, False), (1, False)] for e in order]
        runs = [cut.schedule('order', d, pages, order, c, rng) for c in product(*options)]
        out[order] = len(cut.both_inclusions(('order', order), *zip(*runs)))
    return out


def main():
    stats = Counter()
    for leaves in (1, 2, 3):
        for seq in g7.sequents(leaves):
            quotient(seq, 4, 1, stats)
    print('quotient, 1..3 leaves with units, 1..4 vertices, <=1 contraction', dict(stats))
    more = Counter()
    for seq in (g7.PQ, (('&', 1, 1), -1, -1), (('&', 1, -1), 1, -1), (g7.TT, g7.TT),
                (1, -1, 1, -1)):
        quotient(seq, 4, 1, more)
    print('quotient, five targets with 4 leaves, 1..4 vertices, <=1 contraction', dict(more))
    check(stats['rejected'] and stats['accepted'], 'both kinds occur')
    truth = Counter()
    for leaves in (1, 2, 3):
        units(leaves, 4, truth)
    print('validity with units, 1..3 leaves, 1..4 vertices', dict(truth))
    found = Counter()
    for leaves in (1, 2, 3, 4):
        searched(leaves, found)
    print('proof search without units, 1..4 leaves, 2 atoms', dict(found))
    moved = Counter()
    swap(moved)
    print('swap of equal formulas in 1, -1, 1, 1..4 vertices', dict(moved))
    check(moved['changed'], 'the negative control must change a class')
    separations()
    counts = orders()
    print('classes for the two orders', counts)
    check(sorted(counts.values()) == [2, 4], counts)
    print('G10 checks passed.')


if __name__ == '__main__':
    main()
