"""Mix-free checks for MIXFREE.md. Run with python -B scripts/classical_propositional/check_mixfree.py."""

from collections import Counter

import lk_weak as w
import lkstar as lk


def mix_count(t):
    return (t.rule == "Mix") + sum(map(mix_count, t.children))


def check_g4():
    stats = Counter()
    for _, sequents, bound in lk.suite(None):
        for seq in sequents:
            ps = lk.proofs(seq, bound)
            counts = list(map(mix_count, ps))
            graph = lk.move_graph(ps)
            changes = sum(counts[i] != counts[j]
                          for pairs in graph.values() for i, j in pairs)
            free = [p for p, m in zip(ps, counts) if not m]
            # move_graph also checks that no generated move leaves this list.
            restricted = lk.move_graph(free)
            classes = lk.components(len(free), restricted)
            control = lk.components(len(free), restricted, omit="C comm")
            cp = [lk.cp_key(p) for p in free]
            stats.update(sequents=1, derivations=len(ps),
                         edges=sum(map(len, graph.values())), changes=changes,
                         free=len(free), cp=len(set(cp)), components=len(set(classes)),
                         mismatches=lk.disagreements(cp, classes)[0],
                         without_ctr_comm=lk.disagreements(cp, control)[0])
    print("LK*", dict(stats))
    assert stats["changes"] == stats["mismatches"] == 0
    assert stats["without_ctr_comm"] > 0


def connect(left, right):
    return ("and", (4,), (0, 4), ("W", (0, 4), w.lit(2), left),
            (1, 4), ("W", (1, 4), w.lit(2), right))


def word(t):
    return [s[3][1] for _, s in w.positions(t) if s[0] == "ax"]


def check_reconnection(p):
    # Claude's control. Join the two negative ends by disjunction, then
    # attach a new axiom by conjunction. The two old wires now share a neighbour.
    moved = w.rename(p, {(1,): (0, 0, 5), (3,): (1, 0, 5)})
    disj = ("or2", (0, 5), (0, 0, 5), (1, 0, 5), moved)
    ax = ("ax", (1, 5), (6,), w.lit(3))
    t = ("and", (5,), (0, 5), disj, (1, 5), ax)
    assert w.well_formed(t, any_c=False)
    assert w.nodes(t) == 8 and w.count_rule(t, "mix") == 0
    assert w.count_rule(w.eps(t), "mix") == 1
    _, ends, edges = w.hub(t)
    wires = {wire for wire, _ in ends}
    links = {frozenset(wire for wire, _ in edge) for edge in edges}
    assert len(wires) == 3 and len(links) == 2
    assert all(len(pair) == 2 for pair in links) and set().union(*links) == wires
    print("LK*W control: three connected live wires, one Mix in the core")


def check_weak():
    ax0 = ("ax", (0,), (1,), w.lit(0))
    ax1 = ("ax", (2,), (3,), w.lit(1))
    p, q = connect(ax0, ax1), connect(ax1, ax0)
    for t, l, r in [(p, ax0, ax1), (q, ax1, ax0)]:
        assert w.well_formed(t, any_c=False)
        assert w.nodes(t) == 5 and w.count_rule(t, "mix") == 0
        assert w.eps(t) == ("mix", l, r)
        assert w.count_rule(w.gc(t), "mix") == 1
        _, ends, edges = w.hub(t)
        assert len(ends) == 4 and not edges
    assert w.conclusion(p) == w.conclusion(q) and w.cp_iso(p, q)
    assert word(p) == [0, 1] and word(q) == [1, 0]
    print("LK*W pair: five nodes each, same target, two live wires, no edges, one Mix in each core")
    check_reconnection(p)

    sizes = Counter()
    for n, t in w.small_derivations(4):
        if w.count_rule(t, "mix") == 0:
            sizes[n] += 1
            assert w.count_rule(w.gc(t), "mix") == 0
    print("Mix-free LK*W below five nodes, by size", dict(sizes))


if __name__ == "__main__":
    check_g4()
    check_weak()
