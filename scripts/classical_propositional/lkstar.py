"""Bounded exhaustive search for the three classifications in docs/classical/propositional/proofs/LKSTAR.md. Python 3.10+, standard library only.

Formulas are signed nonzero integers or ('&' / '|', left, right). A root slot
followed by 0/1 for logical branches and 2/3 for contraction inputs names an
occurrence *throughout* a proof. Removing 2/3 at the end gives its leaf.
Contexts have no exchange steps. Both Mix orders and both contraction inputs
are explicit. See LKSTAR.md for the bounds, equations and counting conventions.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from functools import cache, lru_cache
from itertools import permutations, product, zip_longest
from typing import NamedTuple

Formula = int | tuple[str, "Formula", "Formula"]
Pos = tuple[int, ...]
Context = tuple[tuple[Pos, Formula], ...]


class Proof(NamedTuple):
    rule: str
    at: Pos                     # () for Mix, positive endpoint for Ax
    children: tuple[Proof, ...] = ()
    negative: Pos = ()          # Ax only


def splits(ctx: Context):
    """All ordered partitions, retaining identity even for equal formulas."""
    for mask in range(1 << len(ctx)):
        left, right = [], []
        for i, entry in enumerate(ctx):
            (left if mask & (1 << i) else right).append(entry)
        yield tuple(left), tuple(right)


@lru_cache(maxsize=32768)
def profiles(fs: tuple[Formula, ...], k: int):
    """Necessary conditions for a subtree, ignoring all context splits.

    Record (signed literal counts by atom, used literals minus twice the
    number of & rules). Both coordinates add over independent occurrences.
    In a proof the first is zero and the second is 2 * (1 + #Mix), since
    each binary inference increases the number of axioms by one.
    """
    a, *rest = fs
    if rest:
        left, right, cost = (a,), tuple(rest), 0
    elif isinstance(a, int):
        # k contractions on a literal give k+1 copies.
        count = k + 1 if a > 0 else -k - 1
        return {((0,) * (abs(a) - 1) + (count,), k + 1)}
    else:
        op, x, y = a
        left, right, cost = (x,), (y,), 2 if op == "&" else 0

    result = set()
    for i in range(k + 1):
        for (u, r), (v, s) in product(profiles(left, i), profiles(right, k - i)):
            balance = tuple(x + y for x, y in zip_longest(u, v, fillvalue=0))
            result.add((balance, r + s - cost))
    if not rest and not isinstance(a, int):
        if a[0] == "|":
            result.update(profiles(left, k), profiles(right, k))
        elif k:  # contraction on a conjunction
            result.update(profiles((a, a), k - 1))
    return result


@cache
def derive(ctx: Context, k: int) -> tuple[Proof, ...]:
    """Backward search with EXACTLY k contractions, including in both premises."""
    if not ctx or not any(not any(b) and s >= 2
                          for b, s in profiles(tuple(a for _, a in ctx), k)):
        return ()

    out = []
    if len(ctx) == 2 and k == 0:
        (p, a), (q, b) = ctx
        if isinstance(a, int) and b == -a:
            out.append(Proof("Ax", p if a > 0 else q, negative=q if a > 0 else p))

    def binary(rule, at, left, right):
        for i in range(k + 1):
            ps = derive(left, i)
            if ps:
                for u, v in product(ps, derive(right, k - i)):
                    out.append(Proof(rule, at, (u, v)))

    for i, (p, a) in enumerate(ctx):
        rest = ctx[:i] + ctx[i + 1:]
        if k and (isinstance(a, int) or a[0] == "&"):
            copies = ((p + (2,), a), (p + (3,), a))
            for child in derive(copies + rest, k - 1):
                out.append(Proof("C", p, (child,)))
        if isinstance(a, int):
            continue
        op, x, y = a
        lhs, rhs = (p + (0,), x), (p + (1,), y)
        if op == "|":
            for rule, used in (("V0", (lhs,)), ("V1", (rhs,)), ("V", (lhs, rhs))):
                for child in derive(used + rest, k):
                    out.append(Proof(rule, p, (child,)))
        else:
            for left, right in splits(rest):
                binary("&", p, (lhs,) + left, (rhs,) + right)
    if len(ctx) > 1:
        for left, right in splits(ctx):
            if left and right:
                binary("Mix", (), left, right)
    return tuple(out)


def proofs(sequent: tuple[Formula, ...], bound: int) -> list[Proof]:
    ctx = tuple(((i,), a) for i, a in enumerate(sequent))
    try:
        return [p for k in range(bound + 1) for p in derive(ctx, k)]
    finally:
        derive.cache_clear()


# I. Traverse inference instances. The addresses before erasure are unique
# token IDs. No expansion trees or permutation steps are used here.
def over(address: Pos, root: Pos) -> bool:
    return address[:len(root)] == root


def leaf(p: Pos) -> Pos:
    return p[:1] + tuple(d for d in p[1:] if d < 2)


def direct(p: Proof):
    couples = []
    edges = []

    def trace(t):
        if t.rule == "Ax":
            couples.append((t.at, t.negative))
            return [t.at, t.negative]
        left = trace(t.children[0])
        if len(t.children) == 1:
            return left
        right = trace(t.children[1])
        if t.rule == "&":
            xs = [s for s in left if over(s, t.at + (0,))]
            ys = [s for s in right if over(s, t.at + (1,))]
            assert xs and ys
            edges.extend(product(xs, ys))
        return left + right

    tokens = trace(p)
    assert len(set(tokens)) == len(tokens)
    return couples, edges


def cp_key(p: Proof):
    """Fix leaf images first. Only links with identical images may be permuted."""
    couples, edges = direct(p)
    groups = defaultdict(list)
    for x, y in couples:
        groups[leaf(x), leaf(y)].append((x, y))
    labels = tuple(sorted(key for key, group in groups.items() for _ in group))

    def adjacency(order):
        # Signed numbers identify the two ends of a couple. Each edge is
        # undirected, and isolated tokens are retained through labels.
        ids = {}
        for i, (x, y) in enumerate((pair for group in order for pair in group), 1):
            ids[x], ids[y] = i, -i
        return tuple(sorted(tuple(sorted((ids[x], ids[y]))) for x, y in edges))

    orders = product(*(permutations(groups[k]) for k in sorted(groups)))
    return labels, min(map(adjacency, orders))


# EN. Independently evaluate the annotated calculus, working up from axioms.
# A tree is a tuple of witnesses (signed numbers or pairs of subtrees), or a
# disjunction ('|', tree, tree) with () for a missing disjunct.
def addressed_expansion(p: Proof):
    count = 0

    def visit(t):
        nonlocal count
        if t.rule == "Ax":
            count += 1
            return {t.at: (count,), t.negative: (-count,)}
        forest = visit(t.children[0])
        if len(t.children) == 2:
            other = visit(t.children[1])
            assert forest.keys().isdisjoint(other)
            forest.update(other)
        a = t.at
        if t.rule == "C":
            forest[a] = forest.pop(a + (2,)) + forest.pop(a + (3,))
        elif t.rule == "&":
            forest[a] = ((forest.pop(a + (0,)), forest.pop(a + (1,))),)
        elif t.rule != "Mix":
            left = () if t.rule == "V1" else forest.pop(a + (0,))
            right = () if t.rule == "V0" else forest.pop(a + (1,))
            forest[a] = ("|", left, right)
        return forest

    return visit(p), count


def expansion(p: Proof):
    forest, count = addressed_expansion(p)
    return tuple(forest[(i,)] for i in range(len(forest))), count


@lru_cache(maxsize=4096)
def canonical_net(trees, n):
    """Try all wire bijections, sorting the witnesses *inside each* sum."""
    def rename(t, names):
        if not t:
            return ()
        if t[0] == "|":
            return ("|", rename(t[1], names), rename(t[2], names))
        if isinstance(t[0], int):
            return tuple(sorted(names[x - 1] if x > 0 else -names[-x - 1] for x in t))
        return tuple(sorted((rename(a, names), rename(b, names)) for a, b in t))

    return min(tuple(rename(t, names) for t in trees)
               for names in permutations(range(1, n + 1)))


def net_key(p: Proof):
    return canonical_net(*expansion(p))


def reconstruct(sequent, cp):
    """Separate experiment for the G3 plan. Only the sequent and I are inputs."""
    labels, edges = cp
    where = {i: x for i, (x, _) in enumerate(labels, 1)}
    where.update({-i: y for i, (_, y) in enumerate(labels, 1)})

    def recover(a, path, tokens):
        if not tokens:
            return ()  # default weakening
        if isinstance(a, int):
            return tuple(sorted(tokens))
        op, x, y = a
        lhs, rhs = path + (0,), path + (1,)
        left = {v for v in tokens if over(where[v], lhs)}
        right = tokens - left
        if op == "|":
            return ("|", recover(x, lhs, left), recover(y, rhs, right))

        # Restrict to edges across these two children, ignoring edges inside
        # either child. Every component should meet both sides of the cut.
        adj = {v: set() for v in tokens}
        for u, v in edges:
            if (u in left and v in right) or (v in left and u in right):
                adj[u].add(v)
                adj[v].add(u)
        pending = set(tokens)
        witnesses = []
        while pending:
            part, todo = set(), [pending.pop()]
            while todo:
                u = todo.pop()
                part.add(u)
                todo.extend(adj[u] & pending)
                pending.difference_update(adj[u])
            if not (left & part and right & part):
                raise ValueError(f"one-sided component at {path}: {cp}")
            witnesses.append((recover(x, lhs, left & part), recover(y, rhs, right & part)))
        return tuple(witnesses)

    trees = tuple(recover(a, (i,), {v for v in where if where[v][0] == i})
                  for i, a in enumerate(sequent))
    return canonical_net(trees, len(labels))


# G4. Generate explicit neighbours without consulting either invariant.
def readdress(t: Proof, changes: dict[Pos, Pos]) -> Proof:
    """Transport whole occurrences, including all descendants of each copy."""
    def move(p):
        for old, new in changes.items():
            if over(p, old):
                return new + p[len(old):]
        return p

    return Proof(t.rule, move(t.at), tuple(readdress(c, changes) for c in t.children),
                 move(t.negative))


def replace(t: Proof, i: int, child: Proof) -> Proof:
    return t._replace(children=t.children[:i] + (child,) + t.children[i + 1:])


def uses(t: Proof, occurrence: Pos) -> bool:
    # Every non-default premise occurrence reaches an axiom, so this finds
    # which of two subproofs contains a given side-context occurrence.
    if t.rule == "Ax":
        return over(t.at, occurrence) or over(t.negative, occurrence)
    return any(uses(c, occurrence) for c in t.children)


def root_moves(t: Proof):
    """One orientation suffices for each equation. Components are undirected."""
    if t.rule == "C":
        child, = t.children
        x, y = t.at + (2,), t.at + (3,)
        yield "C comm", replace(t, 0, readdress(child, {x: y, y: x}))
        if child.rule == "C" and child.at == x:
            # ((a,b),c) -> (a,(b,c)) at a single occurrence
            moved = readdress(child.children[0],
                               {x + (2,): x, x + (3,): y + (2,), y: y + (3,)})
            yield "C assoc", replace(t, 0, Proof("C", y, (moved,)))
    if t.rule == "Mix":
        a, b = t.children
        yield "Mix comm", Proof("Mix", (), (b, a))
        if a.rule == "Mix":
            x, y = a.children
            yield "Mix assoc", Proof("Mix", (), (x, Proof("Mix", (), (y, b))))

    for i, s in enumerate(t.children):
        if s.rule == "Ax" or t.rule == s.rule == "Mix":
            continue
        if t.at and s.at and (over(t.at, s.at) or over(s.at, t.at)):
            continue  # one inference consumes the other's principal occurrence
        family = "/".join(sorted((t.rule, s.rule)))
        if len(s.children) == 1:
            # s moves down across a unary rule, & or Mix. For the reverse
            # direction its inputs would have to be in the same premise.
            yield family, replace(s, 0, replace(t, i, s.children[0]))
        elif len(t.children) == 2:
            # Rotate two binary rules, keeping each subderivation exactly
            # once and each logical premise on its original side.
            for j, branch in enumerate(s.children):
                if t.rule == "Mix" or uses(branch, t.at + (i,)):
                    yield family, replace(s, j, replace(t, i, branch))


def moves(t: Proof):
    yield from root_moves(t)
    for i, child in enumerate(t.children):
        for family, new in moves(child):
            yield family, replace(t, i, new)


def move_graph(ps: list[Proof]):
    index = {p: i for i, p in enumerate(ps)}
    if len(index) != len(ps):
        raise AssertionError("duplicate derivation in backward search")
    by_family = defaultdict(set)
    for i, p in enumerate(ps):
        for family, q in moves(p):
            if q not in index:
                raise AssertionError(f"{family} leaves the enumerated set: {p!r} -> {q!r}")
            j = index[q]
            if i != j:
                by_family[family].add((min(i, j), max(i, j)))
    return by_family


def components(n, graph, omit=None):
    parent = list(range(n))

    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for family, pairs in graph.items():
        if family != omit:
            for i, j in pairs:
                parent[find(i)] = find(j)
    return [find(i) for i in range(n)]


def pair_count(keys):
    return sum(n * (n - 1) // 2 for n in Counter(keys).values())


def disagreements(xs, ys):
    """Unordered pairs in exactly one equivalence relation, and one witness."""
    common = pair_count(zip(xs, ys, strict=True))
    count = pair_count(xs) + pair_count(ys) - 2 * common
    if count:
        for a, b in ((xs, ys), (ys, xs)):
            first = {}
            for i, key in enumerate(a):
                j = first.setdefault(key, i)
                if b[i] != b[j]:
                    return count, (j, i)
        raise AssertionError("missing mismatch witness")
    return 0, None


def check(sequent, bound, *, ablate=True):
    ps = proofs(sequent, bound)
    cp = [cp_key(p) for p in ps]
    en = [net_key(p) for p in ps]
    graph = move_graph(ps)
    perm = components(len(ps), graph)
    stats = Counter(sequents=1, provable=int(bool(ps)), derivations=len(ps),
                    I=len(set(cp)), EN=len(set(en)), G4=len(set(perm)))
    for name, x, y in (("I/EN", cp, en), ("EN/G4", en, perm)):
        count, witness = disagreements(x, y)
        stats[name] = count
        if witness:
            i, j = witness
            print(f"{name}: {count} disagreeing pairs on {sequent}, k <= {bound}")
            print(f"  {ps[i]}\n  {ps[j]}")
    recovered = {g: reconstruct(sequent, g) for g in set(cp)}
    for p, g, net in zip(ps, cp, en, strict=True):
        if recovered[g] != net:
            if not stats["rebuild"]:
                print(f"reconstruction mismatch on {sequent}: {p}")
            stats["rebuild"] += 1
    for family, edges in graph.items():
        stats["moves", family] = len(edges)
        if ablate:
            without = components(len(ps), graph, omit=family)
            stats["extra", family] = len(set(without)) - stats["G4"]
    return stats


@cache
def formulas(n: int, atoms: int) -> tuple[Formula, ...]:
    """All ordered unit-free formulas on the given alphabet with n leaves."""
    if n == 1:
        return tuple(s * i for i in range(1, atoms + 1) for s in (1, -1))
    return tuple((op, a, b)
                 for op in ("&", "|") for i in range(1, n)
                 for a in formulas(i, atoms) for b in formulas(n - i, atoms))


def sequents(n: int, atoms: int):
    """All ordered lists of formulas with n leaves in total."""
    if n == 0:
        yield ()
    for size in range(1, n + 1):
        for a in formulas(size, atoms):
            for ctx in sequents(n - size, atoms):
                yield (a,) + ctx


PEIRCE = (("|", ("&", ("|", -1, 2), -1), 1),)
REMARK4 = (-1, ("&", ("&", 1, 1), 1))
SECTION511 = (("&", ("|", -1, -2), ("|", -3, -4)),
              ("&", ("|", 1, 3), ("|", 2, 4)))

# The named cases replace their entries in the exhaustive ranges, if any.
CASES = (
    ("Peirce", PEIRCE, 1),
    ("Remark 4", REMARK4, 2),
    ("Section 5.1.1", SECTION511, 1),
    ("Mix and C", (1, -1, 1, -1), 2),
    ("Parallel links", (("&", 1, 2), -1, -2), 3),
    ("Three Mix inputs", (1, -1, 1, -1, 1, -1), 0),
    ("Three tensor copies", (("&", 1, ("|", 2, -2)), ("&", -1, ("&", -1, -1))), 2),
)


def suite(custom):
    if custom:
        atoms, leaves, bound = custom
        for n in range(1, leaves + 1):
            yield f"{atoms} atoms, {n} leaves", sequents(n, atoms), bound
        return
    special = {s for _, s, _ in CASES}
    for n, atoms, k in ((1, 2, 2), (2, 2, 2), (3, 2, 2), (4, 2, 1), (5, 1, 0)):
        label = f"alphabet {atoms}, leaves {n}"
        yield label, (s for s in sequents(n, atoms) if s not in special), k
    for label, s, k in CASES:
        yield label, [s], k


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grid", type=int, nargs=3, metavar=("ATOMS", "LEAVES", "K"),
                        help="replace the default suite by all nonempty sequents "
                             "up to LEAVES, with at most K contractions")
    args = parser.parse_args()
    if args.grid and (min(args.grid[:2]) < 1 or args.grid[2] < 0):
        parser.error("ATOMS and LEAVES must be positive and K nonnegative")

    columns = ("sequents", "provable", "derivations", "I", "EN", "G4", "I/EN", "EN/G4", "rebuild")
    fmt = "{:<21} {:>2} " + " ".join("{:>" + str(max(len(c), 6)) + "}" for c in columns)
    print(fmt.format("group", "K", *columns))
    total = Counter()
    for label, cases, k in suite(args.grid):
        row = Counter()
        for s in cases:
            row.update(check(s, k))
        print(fmt.format(label, k, *(row[c] for c in columns)), flush=True)
        total.update(row)
    print(fmt.format("total", "", *(total[c] for c in columns)))
    print("I/EN and EN/G4 count disagreeing unordered pairs. Rebuild counts failed reconstructions.")
    print("\nfamily         moves  extra classes if omitted")
    families = sorted(key[1] for key in total if isinstance(key, tuple) and key[0] == "moves")
    for f in families:
        print(f"{f:<13} {total['moves', f]:6} {total['extra', f]:9}")
    return int(any(total[key] for key in ("I/EN", "EN/G4", "rebuild")))


if __name__ == "__main__":
    raise SystemExit(main())
