"""Recognition and constructive sequentialization for G7c.

Use the G7 convention (sites, colours, edges). A site starts with the
root index. The input promise is an Annals proof over exactly the given
sequent. check_g7.validate checks that promise separately.
"""
from dataclasses import dataclass
from itertools import product

if __package__:
    from .check_g7 import T, F, Proof, check, lk
else:
    from check_g7 import T, F, Proof, check, lk


@dataclass(frozen=True)
class Result:
    covers: bool
    join_ok: bool
    unit_ok: bool
    pairs: int
    singles: int
    joins: int

    @property
    def accepted(self):
        return self.covers and self.join_ok and self.unit_ok

    @property
    def mixes(self):
        return self.pairs + self.singles - self.joins - 1 if self.accepted else None

    def realizes(self, k):
        return self.accepted and k >= 0 and self.mixes == k


def components(vertices, adjacent):
    """Components of the FULL induced graph, including isolates."""
    todo = set(vertices)
    while todo:
        stack = [next(iter(todo))]
        todo.remove(stack[0])
        part = []
        while stack:
            x = stack.pop()
            part.append(x)
            neighbours = todo.intersection(adjacent[x])
            todo.difference_update(neighbours)
            stack.extend(neighbours)
        yield tuple(part)


def adjacency(data):
    sites, _, edges = data
    adj = {x: set() for x in sites}
    for edge in edges:
        x, y = edge
        adj[x].add(y)
        adj[y].add(x)
    return adj


def recognize(sequent, data):
    """No proof or forest is consulted. Keep the global and sliced tests separate."""
    sites, colours, _ = data
    adj = adjacency(data)
    ones = {c[0] for c in colours if len(c) == 1}
    roots = [[] for _ in sequent]
    for x, site in sites.items():
        roots[site[0]].append(x)
    good, count = True, 0

    def sides(vs, depth):
        left, right = [], []
        for v in vs:
            (left, right)[sites[v][depth]].append(v)
        return left, right

    def global_test(a, vs, depth):
        nonlocal good, count
        if not isinstance(a, tuple):
            return
        if a[0] == "&":
            for block in components(vs, adj):
                count += 1
                l, r = sides(block, depth)
                if not l or not r or any(y not in adj[x] for x in l for y in r):
                    good = False
        for b, child in zip(a[1:], sides(vs, depth)):
            global_test(b, child, depth+1)

    def unit_test(a, vs, depth):
        if not vs:
            return True
        if a == T:
            return len(vs) == 1 and vs[0] in ones
        if a == F:
            return False
        if isinstance(a, int):
            return True  # The signed literal condition is part of the input promise.
        groups = components(vs, adj) if a[0] == "&" else (vs,)
        return all(unit_test(b, child, depth+1) for part in groups
                   for b, child in zip(a[1:], sides(part, depth)))

    for a, vs in zip(sequent, roots):
        global_test(a, vs, 1)
    units = all(unit_test(a, vs, 1) for a, vs in zip(sequent, roots))
    return Result(all(roots), good, units, len(colours)-len(ones), len(ones), count)


@dataclass(frozen=True)
class Tree:
    rule: str
    vertices: tuple
    children: tuple = ()


def decode(sequent, data):
    """Reconstruct raw trees using the original vertices. None means an absent tree."""
    sites, colours, _ = data
    adj = adjacency(data)
    one = {c[0] for c in colours if len(c) == 1}

    def fold(ts):
        t, *rest = ts
        for u in rest:
            t = Tree("C", t.vertices + u.vertices, (t, u))
        return t

    def visit(a, vs, depth):
        if not vs:
            return None
        if a == T:
            check(len(vs) == 1 and vs[0] in one, "bad top slice")
            return Tree("Ax", vs)
        check(a != F, "live zero")
        if isinstance(a, int):
            return fold(Tree("Ax", (x,)) for x in vs)

        def children(group):
            return tuple(visit(a[i+1], tuple(x for x in group if sites[x][depth] == i),
                               depth+1) for i in (0, 1))

        if a[0] == "|":
            l, r = children(vs)
            rule = "V" if l and r else ("V0" if l else "V1")
            return Tree(rule, vs, tuple(t for t in (l, r) if t))
        tensors = []
        for part in components(vs, adj):
            l, r = children(part)
            check(l and r, "one-sided tensor")
            check(all(y in adj[x] for x in l.vertices for y in r.vertices), "incomplete join")
            tensors.append(Tree("&", part, (l, r)))
        return fold(tensors)

    rows = tuple(visit(a, tuple(x for x in sites if sites[x][0] == i), 1)
                 for i, a in enumerate(sequent))
    check(all(rows), "unhit root")
    return rows


def extract(rows):
    """Re-extract exact named records and edges, independently of the proof search."""
    sites, edges = {}, set()

    def visit(x, t):
        if t.rule == "Ax":
            v, = t.vertices
            check(v not in sites, "duplicate vertex")
            sites[v] = x
        elif t.rule == "C":
            for u in t.children:
                visit(x, u)
        else:
            if t.rule == "&":
                l, r = t.children
                edges.update(map(frozenset, product(l.vertices, r.vertices)))
            for i, u in enumerate(t.children, int(t.rule == "V1")):
                visit(x+(i,), u)
    for i, t in enumerate(rows):
        visit((i,), t)
    return sites, edges


def sequentialize(rows, colours):
    """Search finite partitions at the frontier, preserving whole colours."""
    mate = {x: y for c in colours if len(c) == 2 for x, y in (c, c[::-1])}
    positive = {c[0] for c in colours}

    def closed(block):
        vs = {v for _, t in block for v in t.vertices}
        return all(mate[v] in vs for v in vs if v in mate)

    def build(ctx):
        check(ctx and closed(ctx), "bad premise")
        for i, (x, t) in enumerate(ctx):
            rule = t.rule
            if rule in ("C", "V", "V0", "V1"):
                start = {"C": 2, "V1": 1}.get(rule, 0)
                kids = tuple((x+(j,), u) for j, u in enumerate(t.children, start))
                return Proof(rule, x, (build(kids+ctx[:i]+ctx[i+1:]),))
        for i, (x, t) in enumerate(ctx):
            if t.rule == "&":
                for a, b in lk.splits(ctx[:i]+ctx[i+1:]):
                    l = ((x+(0,), t.children[0]),)+a
                    r = ((x+(1,), t.children[1]),)+b
                    if closed(l) and closed(r):
                        return Proof("&", x, (build(l), build(r)))
        check(all(t.rule == "Ax" for x, t in ctx), "no splitting tensor")
        loc = {t.vertices[0]: x for x, t in ctx}
        axioms = [Proof("Ax", x, negative=loc[mate[v]] if v in mate else ())
                  for v, x in loc.items() if v in positive]
        p, *rest = axioms
        for q in rest:
            p = Proof("Mix", (), (p, q))
        return p

    return build(tuple(((i,), t) for i, t in enumerate(rows)))
