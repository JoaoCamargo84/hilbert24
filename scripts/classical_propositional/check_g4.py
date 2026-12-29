"""Bounded checks of the four G4 lemma statements (docs/classical/propositional/proofs/G4_PROOF.md). Standard library only.

Run from the project root:

    python -m scripts.classical_propositional.check_g4                  # G2 suite, G4 cases, closure, controls
    python -m scripts.classical_propositional.check_g4 --grid 1 5 1     # a larger grid, as in lkstar.py --grid

A *class* is a connected component of the permutation-move graph of lkstar.py. For a root
sequent and a net, `requests` lists the last rules that the lemmas promise:

    FV   the ∨-rule at a disjunctive root o                         (F∨)
    FC   a contraction at o with the witnesses split S₁ + S₂,
         for every ordered split into two nonempty parts            (FC)
    MIX  a Mix with left part Γ₁, whenever no wire joins Γ₁ and Γ₂  (MIX)
    AND  the ∧ at o (single witness t∧s) with left context Γ₁,
         whenever no wire joins t ∪ Γ₁ with s ∪ Γ₂                  (AND)

`exposed` reads the same description off the last rule of a derivation. A class passes
when the two sets coincide: every promised last rule occurs (the lemmas), and every last
rule that occurs is promised (the hypotheses are exact). Axioms expose nothing.
"""

from __future__ import annotations

import argparse
import time
from collections import Counter, defaultdict, deque
from itertools import permutations, product

from scripts.classical_propositional import lkstar as lk

LEMMAS = ("FV", "FC", "MIX", "AND")

# Named sequents for G4. Most exercise the hard AND case: the ∧ at o is already last,
# but the requested split differs. The last two are the worked examples of docs/classical/propositional/proofs/G4_PROOF.md.
# Atoms 1–4 are a, b, c, d; a negative number is a negation.
G4_CASES = (
    ("a&b, ~a, ~b, c, ~c", (("&", 1, 2), -1, -2, 3, -3), 2),
    ("a&b, ~a, ~b, c, ~c, d, ~d", (("&", 1, 2), -1, -2, 3, -3, 4, -4), 0),
    ("(a&b)&c, ~a, ~b, ~c, d, ~d", (("&", ("&", 1, 2), 3), -1, -2, -3, 4, -4), 0),
    ("a&b, ~a, ~b, c&d, ~c, ~d", (("&", 1, 2), -1, -2, ("&", 3, 4), -3, -4), 0),
    ("a&b, ~a|c, ~b, ~c", (("&", 1, 2), ("|", -1, 3), -2, -3), 1),
    ("a&a, ~a, ~a, a, ~a", (("&", 1, 1), -1, -1, 1, -1), 1),
    ("docs/classical/propositional/proofs/G4_PROOF.md: (a&a)&(a&a), ~a", (("&", ("&", 1, 1), ("&", 1, 1)), -1), 3),
    ("docs/classical/propositional/proofs/G4_PROOF.md: a&b, ~a&c, ~b, ~c, d, ~d", (("&", 1, 2), ("&", -1, 3), -2, -3, 4, -4), 0),
)


# Requests and exposed last rules ------------------------------------------------------

def support(t):
    """Wire names occurring in a tree of lkstar.expansion."""
    if not t:
        return set()
    if t[0] == "|":
        return support(t[1]) | support(t[2])
    if isinstance(t[0], int):
        return set(map(abs, t))
    return set().union(*(support(a) | support(b) for a, b in t))


def open_key(i, left, right, trees, n):
    """The premise net of a contraction at root i, invariant under wire renaming."""
    return i, lk.canonical_net(trees[:i] + (left, right) + trees[i + 1:], n)


def requests(s, trees, n, *, wires=True):
    """Last rules promised by the lemmas. With wires=False the no-shared-wire
    hypotheses of MIX and AND are dropped (a negative control)."""
    roots = tuple(enumerate(map(support, trees)))

    def joined(*parts):
        return set().union(*parts)

    for left, right in lk.splits(roots):
        if left and right and (not wires or joined(*dict(left).values()).isdisjoint(
                joined(*dict(right).values()))):
            yield "MIX", tuple(dict(left))
    for i, (a, t) in enumerate(zip(s, trees, strict=True)):
        if not isinstance(a, int) and a[0] == "|":
            yield "FV", (i, "V" if t[1] and t[2] else "V0" if t[1] else "V1")
        elif len(t) >= 2:
            for x, y in lk.splits(t):
                if x and y:
                    yield "FC", open_key(i, x, y, trees, n)
        elif not isinstance(a, int):
            x, y = t[0]
            for left, right in lk.splits(roots[:i] + roots[i + 1:]):
                if not wires or joined(support(x), *dict(left).values()).isdisjoint(
                        joined(support(y), *dict(right).values())):
                    yield "AND", (i, tuple(dict(left)))


def exposed(p, trees, n):
    """The last rule of p in the vocabulary of `requests`, or None for an axiom."""
    if p.rule == "C":
        forest, k = lk.addressed_expansion(p.children[0])
        i, = p.at
        assert k == n
        return "FC", open_key(i, forest[i, 2], forest[i, 3], trees, n)
    if p.rule.startswith("V"):
        return "FV", (p.at[0], p.rule)
    if len(p.children) == 2:
        forest, _ = lk.addressed_expansion(p.children[0])
        side = tuple(sorted(i for (i, *path) in forest if not path))
        return ("MIX", side) if not p.at else ("AND", (p.at[0], side))
    return None


# One sequent ---------------------------------------------------------------------------

def derivations(s, ks):
    """All derivations of the root sequent s with exactly k contractions, k in ks."""
    ctx = tuple(((i,), a) for i, a in enumerate(s))
    try:
        return [p for k in ks for p in lk.derive(ctx, k)]
    finally:
        lk.derive.cache_clear()


def components(n, graph, omit=frozenset()):
    parent = list(range(n))

    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for family, pairs in graph.items():
        if family not in omit:
            for i, j in pairs:
                parent[find(i)] = find(j)
    return [find(i) for i in range(n)]


def adjacency(n, graph):
    adj = [[] for _ in range(n)]
    for pairs in graph.values():
        for i, j in pairs:
            adj[i].append(j)
            adj[j].append(i)
    return adj


def farthest(adj, sources):
    """Largest number of moves from a class member to the nearest source."""
    dist = dict.fromkeys(sources, 0)
    queue = deque(sources)
    while queue:
        u = queue.popleft()
        for v in adj[u]:
            if v not in dist:
                dist[v] = dist[u] + 1
                queue.append(v)
    return max(dist.values())


def evaluate(s, ps, nets, shapes, graph, *, omit=frozenset(), wires=True,
             adj=None, failures=None):
    """Compare promised and exposed last rules in every class."""
    stats = Counter()
    peaks = Counter()
    classes = defaultdict(list)
    for i, c in enumerate(components(len(ps), graph, omit)):
        classes[c].append(i)
    for members in classes.values():
        wanted = set(requests(s, *nets[members[0]], wires=wires))
        found = Counter(shapes[i] for i in members)
        stats["classes"] += 1
        for r in wanted:
            lemma = r[0]
            direct = found[r]
            stats[lemma, "instances"] += len(members)
            stats[lemma, "direct"] += direct
            stats[lemma, "moved"] += len(members) - direct
            if lemma == "AND":
                stats["AND", "hard"] += sum(m for e, m in found.items() if e and e != r
                                            and e[0] == "AND" and e[1][0] == r[1][0])
            if not direct:
                stats[lemma, "missing"] += 1
                if failures is not None:
                    failures.append(("missing", s, ps[members[0]], r))
            elif adj is not None:
                sources = [i for i in members if shapes[i] == r]
                peaks[lemma] = max(peaks[lemma], farthest(adj, sources))
        for e in found:
            if e is not None and e not in wanted:
                stats[e[0], "unexpected"] += 1
                if failures is not None:
                    failures.append(("unexpected", s, next(ps[i] for i in members
                                                         if shapes[i] == e), e))
    return stats, peaks


# The negative controls: (name, omitted families, keep the wire hypotheses?)
CONTROLS = (
    ("MIX/AND without wire hypothesis", frozenset(), False),
    ("without &/Mix", frozenset({"&/Mix"}), True),
    ("without &/&", frozenset({"&/&"}), True),
    ("without C comm", frozenset({"C comm"}), True),
    ("without C assoc", frozenset({"C assoc"}), True),
)


class Nets:
    """Nets of a list of derivations, computed on demand. Only class representatives are
    needed, so large samples need not keep every net in memory."""

    def __init__(self, ps):
        self.ps, self.cache = ps, {}

    def __getitem__(self, i):
        if i not in self.cache:
            self.cache[i] = lk.expansion(self.ps[i])
        return self.cache[i]


def check(s, ks, *, controls=False, distances=False, failures=None, premises=None):
    """Check one root sequent. Returns (stats, peaks); fills failures and premises."""
    ps = derivations(s, ks)
    stats = Counter(sequents=1, derivations=len(ps))
    if not ps:
        return stats, Counter()
    graph = lk.move_graph(ps)
    nets = Nets(ps)
    pool = {}   # equal shapes share one object, which keeps large samples in memory
    shapes = [pool.setdefault(e, e) for e in (exposed(p, *lk.expansion(p)) for p in ps)]
    adj = adjacency(len(ps), graph) if distances else None
    part, peaks = evaluate(s, ps, nets, shapes, graph, adj=adj, failures=failures)
    stats.update(part)
    if controls:
        for name, omit, wires in CONTROLS:
            part, _ = evaluate(s, ps, nets, shapes, graph, omit=omit, wires=wires)
            for lemma in LEMMAS:
                stats["control", name, lemma] += part[lemma, "missing"]
    if premises is not None:
        premises |= premise_keys(s, ps)
    return stats, peaks


# Premise closure -----------------------------------------------------------------------

def formula_at(s, address):
    f = s[address[0]]
    for d in address[1:]:
        if d < 2:
            f = f[1 + d]
    return f


def leaves(f):
    return 1 if isinstance(f, int) else leaves(f[1]) + leaves(f[2])


def atoms(f):
    return {abs(f)} if isinstance(f, int) else atoms(f[1]) | atoms(f[2])


def rename(f, table):
    if isinstance(f, int):
        return table[abs(f)] * (1 if f > 0 else -1)
    return f[0], rename(f[1], table), rename(f[2], table)


def canonical(sequent):
    """Representative up to the order of roots, renaming atoms and flipping signs.
    Both the derivations and the moves are equivariant under these symmetries."""
    names = sorted(set().union(*map(atoms, sequent)))
    best = None
    for image in permutations(range(1, len(names) + 1)):
        for signs in product((1, -1), repeat=len(names)):
            table = {a: b * e for a, b, e in zip(names, image, signs)}
            key = tuple(sorted((rename(f, table) for f in sequent), key=repr))
            if best is None or repr(key) < repr(best):
                best = key
    return best


def premise_keys(s, ps):
    """The sequent and contraction count of every subderivation, canonicalized."""
    memo, keys, pool = {}, set(), {}

    def visit(t):
        hit = memo.get(id(t))
        if hit is not None:
            return hit
        if t.rule == "Ax":
            addresses, k = frozenset((t.at, t.negative)), 0
        else:
            parts = [visit(c) for c in t.children]
            addresses = frozenset().union(*(a for a, _ in parts))
            k = sum(k for _, k in parts)
            a = t.at
            if t.rule == "C":
                addresses, k = (addresses - {a + (2,), a + (3,)}) | {a}, k + 1
            elif t.rule != "Mix":
                addresses = (addresses - {a + (0,), a + (1,)}) | {a}
        addresses = pool.setdefault(addresses, addresses)
        memo[id(t)] = addresses, k
        keys.add((tuple(formula_at(s, x) for x in sorted(addresses)), k))
        return addresses, k

    for p in ps:
        visit(p)
    return keys


# Reporting -----------------------------------------------------------------------------

def merge(total, peaks, part, part_peaks):
    total.update(part)
    for lemma, d in part_peaks.items():
        peaks[lemma] = max(peaks[lemma], d)


def size(sequent):
    return sum(map(leaves, sequent))


def report_row(label, stats, seconds):
    cells = " ".join(f"{lemma} {stats[lemma, 'instances']:>7}/{stats[lemma, 'moved']:<7}"
                     for lemma in LEMMAS)
    print(f"{label:<34} {stats['derivations']:>9} {stats['classes']:>7} {cells} "
          f"hard {stats['AND', 'hard']:>5} {seconds:7.1f}s", flush=True)


def default_groups():
    """The G2 suite of lkstar.py followed by the named G4 cases."""
    return list(lk.suite(None)) + [(label, [s], k) for label, s, k in G4_CASES]


def run(groups, *, cap=12, closure=True, controls=True, distances=True, report=None):
    """Check every group, then close under premises up to `cap` leaves.

    Returns a dict with the summed counts (`total`), the largest move distances
    (`peaks`), the problems found (`failures`), and the closure counts."""
    failures, premises = [], set() if closure else None
    checked = set()
    total, peaks = Counter(), Counter()
    start = time.time()
    for label, cases, k in groups:
        row, row_peaks, t0 = Counter(), Counter(), time.time()
        for s in cases:
            checked.update((canonical(s), j) for j in range(k + 1))
            merge(row, row_peaks, *check(s, range(k + 1), controls=controls,
                                         distances=distances, failures=failures,
                                         premises=premises))
        if report:
            report(label, row, time.time() - t0)
        merge(total, peaks, row, row_peaks)

    added, skipped = 0, Counter()
    if closure:
        row, row_peaks, t0 = Counter(), Counter(), time.time()
        queue = {(canonical(s), k) for s, k in premises} - checked
        while queue:
            s, k = min(queue, key=lambda q: (size(q[0]), q[1], repr(q)))
            queue.remove((s, k))
            checked.add((s, k))
            if size(s) > cap:
                skipped[size(s)] += 1
                continue
            found = set()
            added += 1
            merge(row, row_peaks, *check(s, [k], controls=controls, distances=distances,
                                         failures=failures, premises=found))
            queue |= {(canonical(t), j) for t, j in found} - checked
        if report:
            report(f"premise closure ({added} new)", row, time.time() - t0)
        merge(total, peaks, row, row_peaks)
    return dict(total=total, peaks=peaks, failures=failures, added=added,
                skipped=skipped, seconds=time.time() - start)


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--grid", type=int, nargs=3, metavar=("ATOMS", "LEAVES", "K"),
                        help="replace the G2 suite and the named G4 cases by a grid")
    parser.add_argument("--cap", type=int, default=12,
                        help="premise closure: largest number of leaves checked (default 12)")
    parser.add_argument("--no-closure", action="store_true")
    parser.add_argument("--no-controls", action="store_true")
    parser.add_argument("--no-distances", action="store_true")
    args = parser.parse_args()
    if args.grid and (min(args.grid[:2]) < 1 or args.grid[2] < 0):
        parser.error("ATOMS and LEAVES must be positive and K nonnegative")

    groups = list(lk.suite(args.grid)) if args.grid else default_groups()
    controls, distances = not args.no_controls, not args.no_distances
    print(f"{'group':<34} {'derivs':>9} {'classes':>7} "
          + " ".join(f"{lemma} {'inst':>7}/{'moved':<7}" for lemma in LEMMAS))
    result = run(groups, cap=args.cap, closure=not args.no_closure, controls=controls,
                 distances=distances, report=report_row)
    total, peaks, failures = result["total"], result["peaks"], result["failures"]
    if not args.no_closure:
        skipped = result["skipped"]
        print(f"premise sequents added: {result['added']}; skipped above {args.cap} leaves: "
              f"{sum(skipped.values())} {dict(sorted(skipped.items()))}")
    report_row("total", total, result["seconds"])

    print("\nlemma  instances  direct  moved  max moves  missing  unexpected")
    for lemma in LEMMAS:
        print(f"{lemma:<6} {total[lemma, 'instances']:>9} {total[lemma, 'direct']:>7} "
              f"{total[lemma, 'moved']:>6} {peaks[lemma] if distances else '-':>10} "
              f"{total[lemma, 'missing']:>8} {total[lemma, 'unexpected']:>11}")
    print(f"hard AND instances (& at o already last, other split): {total['AND', 'hard']}")

    if controls:
        print("\nnegative control                     " + "  ".join(f"{x:>5}" for x in LEMMAS)
              + "   (requests not reached)")
        for name, _, _ in CONTROLS:
            counts = [total["control", name, lemma] for lemma in LEMMAS]
            verdict = "fails as required" if any(counts) else "DOES NOT FAIL"
            print(f"{name:<36} " + "  ".join(f"{c:>5}" for c in counts) + f"   {verdict}")

    if failures:
        kind, s, p, r = min(failures, key=lambda f: (size(f[1]), len(repr(f[2]))))
        print(f"\nFAILED: {len(failures)} problems. Smallest: {kind} {r}\n  sequent {s}\n  {p}")
        return 1
    print("\nAll lemma statements hold on this sample.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
