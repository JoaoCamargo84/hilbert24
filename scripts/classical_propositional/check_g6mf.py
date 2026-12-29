"""Reproducible G6-MF checks. Run python -B scripts/classical_propositional/check_g6mf.py."""
import random
from collections import Counter

if __package__:
    from . import lkstar, lk_weak as w
    from .g6_image import mix_from_cp_key, recognize_mix
else:
    import lkstar
    import lk_weak as w
    from g6_image import mix_from_cp_key, recognize_mix


def strong():
    stats = Counter(mismatches=0)
    for _, sequents, bound in lkstar.suite(None):
        for seq in sequents:
            stats["sequents"] += 1
            for p in lkstar.proofs(seq, bound):
                counts = Counter()

                def visit(d):
                    counts[d.rule] += 1
                    for c in d.children:
                        visit(c)
                visit(p)
                test = mix_from_cp_key(seq, lkstar.cp_key(p))
                stats["derivations"] += 1
                stats["mix_free"] += counts["Mix"] == 0
                stats["mismatches"] += (test.lkstar_mixes != counts["Mix"] or
                                        test.joins != counts["&"])
    print("LK*", dict(stats), flush=True)
    assert not stats["mismatches"]


def recognize_hub(d):
    roots, tokens, edges = w.hub(d)
    atoms = {}
    order = {x: i for i, x in enumerate(roots)}
    seq = [w._to_int_formula(f, atoms) for f in roots.values()]
    idx = {u: i for i, u in enumerate(tokens)}
    sites = [(order[x], *l) for x, l in tokens.values()]
    return recognize_mix(seq, sites, [(idx[u], idx[v]) for u, v in edges])


def has_conj(f):
    return f[0] == 'and' or (f[0] == 'or' and (has_conj(f[1]) or has_conj(f[2])))


def eliminate(d):
    """Replace Mix by two weakenings and an AND, then contract the extra
    root copies. The output is an ordinary full LK proof.
    """
    c = w.conclusion(d)
    x = next(x for x in c if has_conj(c[x]))
    next_name = w.Fresh('g6mf')
    occupied = set(w.ids(d))
    copies = []

    def fresh():
        z = next_name()
        while z in occupied:
            z = next_name()
        return z

    def gadget(a, b, f, z):
        i, j = fresh(), fresh()
        if f[0] == 'and':
            return ('and', z, i, ('W', i, f[1], a), j, ('W', j, f[2], b))
        if has_conj(f[1]):
            return ('or0', z, i, f[2], gadget(a, b, f[1], i))
        return ('or1', z, f[1], j, gadget(a, b, f[2], j))

    def go(t):
        for i in w.CHILD[t[0]]:
            t = w.set_child(t, i, go(t[i]))
        if t[0] != 'mix':
            return t
        y = fresh()
        copies.append(y)
        return gadget(t[1], t[2], c[x], y)

    p = go(d)
    for y in copies:
        p = ('C', x, x, y, p)
    assert w.conclusion(p) == c and w.lax(p) == w.lax(d)
    assert w.count_rule(p, 'mix') == 0
    return p


def check_ordinary(d, full, stats):
    c = w.conclusion(d, any_c=full)
    mixes = w.count_rule(d, 'mix')
    test = recognize_hub(d)
    stats["proofs"] += 1
    stats["input_free"] += mixes == 0
    assert test.image.join_ok
    if not test.has_conj:
        assert test.vertices == 2 * (1 + mixes)
    if test.weak_and_full_mixfree:
        stats["positive"] += 1
        p = eliminate(d) if mixes else d
        stats["rewritten"] += mixes > 0
        assert w.conclusion(p) == c and w.cp_iso(d, p)
        assert w.count_rule(p, 'mix') == 0
        p, _ = w.normalise(p)
        assert w.conclusion(p, any_c=False) == c and w.cp_iso(d, p)
        assert all(t[0] != 'ax' or t[3][0] == 'lit' for _, t in w.positions(p))
        assert w.count_rule(p, 'mix') == 0
    else:
        assert mixes > 0


def main():
    strong()
    counts = Counter()
    for _, d in w.small_derivations(4):
        check_ordinary(d, False, counts)
    print("LK*W up to four nodes", dict(counts), flush=True)
    for full in (False, True):
        rng = random.Random(641)
        counts = Counter()
        for _ in range(500):
            d = w.rand_proof(rng, 6, w.Fresh(), any_c=full, compound=full)
            check_ordinary(d, full, counts)
        print("random", "full" if full else "LK*W", dict(counts), flush=True)
    print("All G6-MF checks passed.")


if __name__ == "__main__":
    main()
