"""G7 bounded checks, run with python -B scripts/classical_propositional/check_g7.py.

Use G4's actual move generator unchanged. Ax with negative=() encodes the
nullary truth rule. Since all real sites start with a root digit,
the dummy address () can never make uses() report a spurious occurrence.
The generator writes paths root first, the reverse of Lean's convention.
"""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product

if __package__:
    from . import lkstar as lk
else:
    import lkstar as lk

T, F = "top", "bot"
TT = ("&", T, T)
PQ = (("&", 1, T), -1, -1)
Proof = lk.Proof


def check(ok, *why):
    if not ok:
        raise AssertionError(why)


def contractible(a):
    return isinstance(a, int) or (isinstance(a, tuple) and a[0] == "&")


@cache
def derive(ctx, k):
    """Every last rule, with exactly k contractions across all branches."""
    if not ctx:
        return ()
    out = []
    if not k:
        if len(ctx) == 1 and ctx[0][1] == T:
            out.append(Proof("Ax", ctx[0][0]))
        if len(ctx) == 2:
            (x, a), (y, b) = ctx
            if isinstance(a, int) and b == -a:
                out.append(Proof("Ax", x if a > 0 else y, negative=y if a > 0 else x))

    def binary(r, x, l, m):
        for j in range(k + 1):
            for p in derive(l, j):
                for q in derive(m, k-j):
                    out.append(Proof(r, x, (p, q)))

    for i, (x, a) in enumerate(ctx):
        side = ctx[:i] + ctx[i+1:]
        if k and contractible(a):
            copied = ((x+(2,), a), (x+(3,), a))
            out.extend(Proof("C", x, (p,)) for p in derive(copied + side, k-1))
        if isinstance(a, tuple):
            op, b, c = a
            l, r = (x+(0,), b), (x+(1,), c)
            if op == "|":
                for rule, used in (("V", (l, r)), ("V0", (l,)), ("V1", (r,))):
                    out.extend(Proof(rule, x, (p,)) for p in derive(used+side, k))
            else:
                for left, right in lk.splits(side):
                    binary("&", x, (l,)+left, (r,)+right)
    for l, r in lk.splits(ctx):
        if l and r:
            binary("Mix", (), l, r)
    return tuple(out)


def typing(proof, sequent):
    """Recompute every addressed conclusion from below, using the target
    only to look up literal names and the types of missing disjuncts."""
    def lookup(x):
        a = sequent[x[0]]
        for d in x[1:]:
            if d in (2, 3):
                check(contractible(a), "illegal copy", x)
            else:
                check(d in (0, 1) and isinstance(a, tuple), "bad slot", x)
                a = a[d+1]
        return a

    def infer(p):
        x, r = p.at, p.rule
        if r == "Ax":
            check(not p.children and x, p)
            a = lookup(x)
            if not p.negative:
                check(a == T, "non-truth singleton", x, a)
                return {x: T}, 0, 0
            check(isinstance(a, int) and a > 0 and lookup(p.negative) == -a, "axiom", p)
            return {x: a, p.negative: -a}, 0, 0
        check(not p.negative and len(p.children) == (2 if r in ("Mix", "&") else 1), p)
        l, m, c = infer(p.children[0])
        if r in ("Mix", "&"):
            u, j, k = infer(p.children[1])
            check(l.keys().isdisjoint(u), "shared occurrence", p)
            if r == "&":
                a = ("&", l.pop(x+(0,)), u.pop(x+(1,)))
            else:
                check(not x, p)
                m += 1
            l.update(u)
            m, c = m+j, c+k
        elif r == "C":
            a = l.pop(x+(2,))
            check(a == l.pop(x+(3,)) and contractible(a), "contraction", p)
            c += 1
        else:
            check(r in ("V", "V0", "V1"), r)
            a = ("|", *(lookup(x+(i,)) if r == "V"+str(1-i) else l.pop(x+(i,))
                        for i in range(2)))
        if r != "Mix":
            check(x not in l and lookup(x) == a, "conclusion", x, a)
            l[x] = a
        check(all(not lk.over(x, y) and not lk.over(y, x) for x, y in combinations(l, 2)),
              "comparable roots", p)
        return l, m, c

    ctx, mixes, contractions = infer(proof)
    check(ctx == {(i,): a for i, a in enumerate(sequent)}, "wrong addressed target", ctx)
    return mixes, contractions


def graph_of(sequent):
    labels, edges = {}, set()

    def visit(x, a):
        if not isinstance(a, tuple):
            labels[x] = a
            return [x]
        l, r = visit(x+(0,), a[1]), visit(x+(1,), a[2])
        if a[0] == "&":
            edges.update(frozenset(pair) for pair in product(l, r))
        return l+r

    for i, a in enumerate(sequent):
        visit((i,), a)
    return labels, edges


def drawing(proof):
    """Direct tracing. A colour is a set of physical token addresses."""
    colours, edges = [], set()

    def trace(p):
        if p.rule == "Ax":
            vs = (p.at, p.negative) if p.negative else (p.at,)
            colours.append(vs)
            return vs
        l = trace(p.children[0])
        if len(p.children) == 1:
            return l
        r = trace(p.children[1])
        if p.rule == "&":
            left = [v for v in l if lk.over(v, p.at+(0,))]
            right = [v for v in r if lk.over(v, p.at+(1,))]
            check(left and right, "empty tensor side", p)
            edges.update(frozenset(pair) for pair in product(left, right))
        return l+r

    vs = trace(proof)
    check(len(vs) == len(set(vs)), "duplicate vertex")
    return {v: lk.leaf(v) for v in vs}, tuple(colours), edges


def validate(target, data):
    labels, links = target
    sites, colours, edges = data
    check(sites and Counter(v for c in colours for v in c) == Counter(sites.keys()), "partition")
    for c in colours:
        atoms = tuple(labels[sites[v]] for v in c)
        check(atoms == (T,) or (len(c) == 2 and isinstance(atoms[0], int)
              and atoms[0] == -atoms[1] and atoms[0] > 0), "axiomatic", atoms)
        check(frozenset(c) not in edges, "proper colour", c)
    adj = {v: set() for v in sites}
    for e in edges:
        x, y = e
        check(frozenset((sites[x], sites[y])) in links, "not a homomorphism")
        adj[x].add(y)
        adj[y].add(x)
    for v in sites:
        for b in labels:
            if frozenset((sites[v], b)) in links:
                check(any(frozenset((sites[u], b)) not in links for u in adj[v]),
                      "skew lifting", v, b)
    for four in combinations(sites, 4):
        group = set(four)
        check(sorted(len(adj[x] & group) for x in group) != [1, 1, 2, 2], "P4", four)
    pairs = [c for c in colours if len(c) == 2]
    for k in range(1, len(pairs)+1):
        for chosen in combinations(pairs, k):
            group = {v for c in chosen for v in c}
            check(not all(len(adj[x] & group) == 1 for x in group), "matching", chosen)


def cp_key(data):
    """Canonicalize a raw drawing over the fixed leaf map, allowing arbitrary
    vertex identifiers. Pair orientations are determined by the target signs."""
    sites, colours, edges = data
    groups = defaultdict(list)
    for c in colours:
        groups[tuple(sites[x] for x in c)].append(c)
    images = tuple(sorted(k for k, cs in groups.items() for _ in cs))

    def adjacency(order):
        idx = {x: i for i, x in enumerate(x for block in order for c in block for x in c)}
        return tuple(sorted(tuple(sorted(idx[v] for v in e)) for e in edges))

    return images, min(adjacency(order) for order in product(
        *(permutations(groups[k]) for k in sorted(groups))))


def expansion(proof, *, fresh_names=False):
    """Independent evaluation, no vertex records. The constant 1 is anonymous.
    Empty tuple is a missing child. Only literal axioms get wire variables."""
    names = []

    def read(p):
        if p.rule == "Ax":
            if not p.negative:
                return {p.at: ("1",)}
            names.append(1001+7*len(names) if fresh_names else len(names)+1)
            return {p.at: (names[-1],), p.negative: (-names[-1],)}
        forest = read(p.children[0])
        if len(p.children) == 2:
            forest.update(read(p.children[1]))
        x = p.at
        if p.rule == "C":
            forest[x] = forest.pop(x+(2,)) + forest.pop(x+(3,))
        elif p.rule == "&":
            forest[x] = ((forest.pop(x+(0,)), forest.pop(x+(1,))),)
        elif p.rule != "Mix":
            forest[x] = ("|", forest.pop(x+(0,), ()), forest.pop(x+(1,), ()))
        return forest

    forest = read(proof)
    return tuple(forest[(i,)] for i in range(len(forest))), tuple(names)


@cache
def net_key(forest, names):
    def rename(t, e):
        if not t or t == ("1",):
            return t
        if t[0] == "|":
            return ("|", rename(t[1], e), rename(t[2], e))
        if isinstance(t[0], int):
            return tuple(sorted(e[i] if i > 0 else -e[-i] for i in t))
        return tuple(sorted((rename(a, e), rename(b, e)) for a, b in t))

    return min(tuple(rename(t, e) for t in forest)
               for order in permutations(names)
               for e in [{x: i for i, x in enumerate(order, 1)}])

def fresh(data):
    """Reverse the colour order and replace all tokens by fresh, unrelated IDs."""
    sites, colours, edges = data
    e = {x: -1000-i for i, x in enumerate(reversed(sites))}
    return ({e[x]: y for x, y in sites.items()},
            tuple(tuple(e[x] for x in c) for c in reversed(colours)),
            {frozenset(e[x] for x in edge) for edge in edges})


def omit(data):
    sites, colours, edges = data
    pairs = tuple(c for c in colours if len(c) == 2)
    kept = {x: sites[x] for c in pairs for x in c}
    return kept, pairs, {e for e in edges if e <= kept.keys()}


def rejected(f, reason):
    try:
        f()
    except AssertionError as err:
        check(reason in str(err), "unexpected reason", err)
        return
    raise AssertionError(("accepted invalid input", reason))


def examples():
    def ax(i):
        return Proof("Ax", (0, i, 0), negative=(i-1,))

    def unit(i):
        return Proof("Ax", (0, i, 1))

    x = Proof("C", (0,), (Proof("Mix", (), tuple(
        Proof("&", (0, i), (ax(i), unit(i))) for i in (2, 3))),))
    y = Proof("&", (0,), (Proof("C", (0, 0), (Proof("Mix", (), tuple(
        Proof("Ax", (0, 0, i), negative=(i-1,)) for i in (2, 3))),)), Proof("Ax", (0, 1))))
    ds = list(map(drawing, (x, y)))
    target = graph_of(PQ)
    for p, d, n, endpoints in zip((x, y), ds, (6, 5), (4, 3), strict=True):
        check(typing(p, PQ) == (1, 1), p)
        validate(target, d)
        check(len(d[0]) == n and len(d[2]) == 2 and len(set.union(*map(set, d[2]))) == endpoints, d)
        check(not omit(d)[2], "naive edge")
        check(frozenset(((0, 0), (0, 1))) in target[1], "missing target edge")
        rejected(lambda: validate(target, omit(d)), "skew lifting")
    check(cp_key(omit(ds[0])) == cp_key(omit(ds[1])), "raw omission")
    check(cp_key(ds[0]) != cp_key(ds[1]), "repaired graphs")
    check(net_key(*expansion(x)) != net_key(*expansion(y)), "P/Q nets")
    lone = Proof("Ax", (0,))
    rejected(lambda: validate(graph_of((F,)), drawing(lone)), "axiomatic")
    rejected(lambda: typing(lone, (F,)), "non-truth singleton")
    # The two unlabelled tensor witnesses coincide, and both must survive.
    copies = tuple(Proof("&", (0, i), (Proof("Ax", (0, i, 0)), unit(i))) for i in (2, 3))
    twice = Proof("C", (0,), (Proof("Mix", (), copies),))
    check(typing(twice, (TT,)) == (1, 1), "unit contraction")
    check(expansion(twice)[0] == (((("1",), ("1",)),)*2,), "lost multiplicity")
    check(twice in derive((((0,), TT),), 1), "missing unit contraction")
    for i in (0, 1):
        default = Proof("V"+str(i), (0,), (Proof("Ax", (0, i)),))
        check(expansion(default)[0] == (("|", () if i else ("1",), ("1",) if i else ()),),
              "default direction")
    print("P/Q: 6 vs 5 vertices, two disjoint vs two incident edges; "
          "omission agrees and fails skew twice. Bottom singleton rejected.")
    return x, y


def run(s, bound, *, old=False, required=()):
    ctx = tuple(((i,), a) for i, a in enumerate(s))
    if old:
        ps = lk.proofs(s, bound)
    else:
        ps = [p for k in range(bound+1) for p in derive(ctx, k)]
        derive.cache_clear()
    index = {p: i for i, p in enumerate(ps)}
    check(len(ps) == len(index) and all(p in index for p in required), "enumeration", s)
    target = graph_of(s)
    cp, nets, counts = [], [], []
    for p in ps:
        m, k = typing(p, s)
        check(0 <= k <= bound, "budget", p)
        counts.append((m, k))
        data = drawing(p)
        validate(target, data)
        key = cp_key(data)
        check(key == cp_key(fresh(data)), "freshness", p)
        cp.append(key)
        nets.append(net_key(*expansion(p)))
        check(nets[-1] == net_key(*expansion(p, fresh_names=True)), "fresh wires", p)
    if old:
        check(nets == [lk.net_key(p) for p in ps], "old nets", s)
        check(lk.disagreements(cp, [lk.cp_key(p) for p in ps])[0] == 0, "old graphs", s)
    # Every vertex in index has already passed typing and the full Annals check.
    # Require membership for each proposal before comparing the cached invariants.
    moves, proposed = defaultdict(set), 0
    for i, p in enumerate(ps):
        for family, q in lk.moves(p):
            proposed += 1
            check(q in index, "not closed", family, p, q)
            j = index[q]
            check(counts[i] == counts[j] and cp[i] == cp[j] and nets[i] == nets[j],
                  "invalid local move", family, p, q)
            if i != j:
                moves[family].add((min(i, j), max(i, j)))
    components = lk.components(len(ps), moves)
    stats = Counter(sequents=1, inhabited=int(bool(ps)), proofs=len(ps), proposals=proposed,
                    edges=sum(map(len, moves.values())), CP=len(set(cp)), EN=len(set(nets)),
                    G4=len(set(components)))
    for name, a, b in (("CP/EN", cp, nets), ("EN/G4", nets, components),
                       ("CP/G4", cp, components)):
        diff, witness = lk.disagreements(a, b)
        stats[name] = diff
        check(diff == 0, name, s, witness)
    net_key.cache_clear()
    return stats, set(moves)


@cache
def formulae(leaves):
    if leaves == 1:
        return (T, F, 1, -1)
    return tuple((op, a, b) for i in range(1, leaves) for op in ("&", "|")
                 for a, b in product(formulae(i), formulae(leaves-i)))


def sequents(leaves):
    if not leaves:
        yield ()
    for i in range(1, leaves+1):
        for a, tail in product(formulae(i), sequents(leaves-i)):
            yield (a,) + tail


def main():
    pq = examples()
    cases = [
        ("P/Q", PQ, 1),
        ("one", (T,), 0),
        ("top tensor", (TT,), 0),
        ("left default", (("|", T, F),), 0),
        ("right default", (("|", F, T),), 0),
        ("repeated roots", (T, T), 0),
        ("contracted truth tensors", (TT,), 2),
        ("unit tensor with two side roots", (TT, T, T), 0),
        ("two tensors", (TT, TT), 1),
        ("nested tensor", (("&", TT, TT), T), 0),
        ("double contraction", (1, -1, T), 2),
        ("both disjunctions", (("|", T, T), ("|", T, T)), 0),
        ("default and contraction", (("|", T, T), TT), 1),
        ("mixed pairs and singletons", (("|", 1, T), ("|", -1, T), T), 1),
    ]
    print("Deterministic. Bounds count contractions inclusively. "
          "Edges are undirected, proposals count all generated orientations.")
    total, families = Counter(), set()

    def report(title, samples):
        subtotal, seen = Counter(), set()
        for stats, moves in samples:
            subtotal.update(stats)
            seen.update(moves)
        print(title, dict(subtotal), "families", len(seen))
        total.update(subtotal)
        families.update(seen)

    for label, s, k in cases:
        result = run(s, k, required=pq if s == PQ else ())
        check(result[0]["proofs"] > 0, label)
        report(f"{label} k<={k}", [result])
    report("ordered grid: 1..3 leaves, top/bot/p/~p, k<=1",
           (run(s, 1) for n in range(1, 4) for s in sequents(n)))
    check(len(families) == 24, "missing G4 family on extended syntax", sorted(families))
    report("original lkstar.CASES at their own bounds",
           (run(s, k, old=True) for _, s, k in lk.CASES))
    print("Total (suites may overlap)", dict(total))
    print("Closed under all 24 G4 families:", ", ".join(sorted(families)))


if __name__ == "__main__":
    main()
