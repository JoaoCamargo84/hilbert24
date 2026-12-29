"""McKinley's cut elimination for expansion nets (section 7 of 1203.4084).

A tree over a literal is ('L', wires), over a conjunction ('C', witnesses) with
pairs of trees, over a disjunction ('D', left, right) with None for the default *.
A state has one tree or None for every root of the conclusion, and cuts (A, t, s)
with t over A and s over the dual of A. Witnesses and cuts are not switched.
"""
from itertools import combinations
from typing import NamedTuple

if __package__:
    from .atomic_cut import Proof
    from .check_g8a import target
    from .compound_cut import cells, dual, open_root, restrict
else:
    from atomic_cut import Proof
    from check_g8a import target
    from compound_cut import cells, dual, open_root, restrict


class State(NamedTuple):
    seq: tuple
    roots: tuple
    cuts: tuple = ()


# Trees and extraction

def tree(g, z, name):
    """The expansion tree of root z. The components of the extraction are the witnesses."""
    f = g.seq[z]
    vs = g.fibre(z)
    if not vs:
        return None
    if isinstance(f, int):
        return 'L', tuple(sorted(name[u] for u in vs))
    if f[0] == '|':
        h = open_root(restrict_root(g, set(vs)), z)
        return 'D', tree(h, z, name), tree(h, z+1, name)
    out = []
    for part in cells(g, z):
        h = open_root(restrict_root(g, part), z)
        a, b = tree(h, z, name), tree(h, z+1, name)
        assert a and b, 'not in the G6 image'
        out.append((a, b))
    return 'C', tuple(out)


def restrict_root(g, vs):
    """Vertices vs only. The mates may leave the set."""
    return Proof(g.seq, {u: s for u, s in g.site.items() if u in vs}, g.mate,
                 frozenset(e for e in g.edges if e <= vs))


def names(g, tag):
    """One name for every wire. Its two ends have opposite signs."""
    name = {}
    for u in g.site:
        if u not in name:
            name[u] = name[g.mate[u]] = tag, len(name)
    return name


def forest(g, tag=0):
    n = names(g, tag)
    return State(g.seq, tuple(tree(g, z, n) for z in range(len(g.seq))))


def start(x, a, y, b):
    """The two nets joined by one cut. The residual contexts keep their order."""
    l, r = forest(x, 0), forest(y, 1)
    assert dual(x.seq[a]) == y.seq[b] and l.roots[a] and r.roots[b]
    return State(l.seq[:a] + l.seq[a+1:] + r.seq[:b] + r.seq[b+1:],
                 l.roots[:a] + l.roots[a+1:] + r.roots[:b] + r.roots[b+1:],
                 ((x.seq[a], l.roots[a], r.roots[b]),))


def proof(s):
    """Extraction of a cut-free state. Unused roots stay empty."""
    assert not s.cuts
    site, edges = {}, set()

    def visit(f, t, path):
        if t is None:
            return []
        if t[0] == 'L':
            us = [(w, f > 0) for w in t[1]]
            site.update({u: path for u in us})
            return us
        if t[0] == 'D':
            return visit(f[1], t[1], path+(0,)) + visit(f[2], t[2], path+(1,))
        us = []
        for a, b in t[1]:
            l, r = visit(f[1], a, path+(0,)), visit(f[2], b, path+(1,))
            edges.update(frozenset((u, v)) for u in l for v in r)
            us += l+r
        return us

    for i, (f, t) in enumerate(zip(s.seq, s.roots)):
        visit(f, t, (i,))
    return Proof(s.seq, site, {(w, p): (w, not p) for w, p in site}, frozenset(edges))


# The graph of a state

class Graph:
    """Nodes with parent, successors, kind and the wires below.

    Kinds are 'sum', 'or', 'pair', 'cut' and 'end'. Sums and disjunctions are switched.
    A place is a path of steps from ('root', i) or ('cut', i).
    """
    def __init__(self, s):
        self.up, self.down, self.kind, self.ends = {}, {}, {}, {}
        self.wires, self.place = {}, {}
        for i, (f, t) in enumerate(zip(s.seq, s.roots)):
            if t is not None:
                self.add(f, t, None, ('root', i))
        for i, (f, l, r) in enumerate(s.cuts):
            c = self.node('cut', None, ('cut', i))
            self.wires[c] = self.add(f, l, c, ('cut', i, 0)) | self.add(dual(f), r, c, ('cut', i, 1))

    def node(self, kind, up, place):
        n = len(self.kind)
        self.kind[n], self.up[n], self.down[n], self.place[place] = kind, up, [], n
        if up is not None:
            self.down[up].append(n)
        return n

    def add(self, f, t, up, place):
        if t[0] == 'L':
            n = self.node('sum', up, place)
            for k, w in enumerate(t[1]):
                m = self.node('end', n, place+(k,))
                self.ends[w, f > 0] = m
                self.wires[m] = {w}
            self.wires[n] = set(t[1])
        elif t[0] == 'D':
            n = self.node('or', up, place)
            self.wires[n] = set().union(*(self.add(f[1+i], c, n, place+(i,))
                                          for i, c in enumerate(t[1:]) if c is not None))
        else:
            n = self.node('sum', up, place)
            for k, w in enumerate(t[1]):
                m = self.node('pair', n, place+(k,))
                self.wires[m] = set().union(*(self.add(f[1+i], c, m, place+(k, i))
                                              for i, c in enumerate(w)))
            self.wires[n] = set().union(*(self.wires[m] for m in self.down[n]))
        return self.wires[n]

    def switched(self, n):
        return self.kind[n] in ('sum', 'or')

    def wire(self, n):
        """The other end of an atomic witness."""
        for (w, p), m in self.ends.items():
            if m == n:
                return self.ends[w, not p]

    def paths(self, n, came, stop, seen):
        """Simple switching paths that arrive at n from came, up to a node of stop."""
        if n in stop:
            yield [n]
            return
        steps = [] if self.up[n] is None else [self.up[n]]
        if not (self.switched(n) and came in self.down[n]):
            steps += self.down[n]
        if self.kind[n] == 'end':
            steps.append(self.wire(n))
        for m in steps:
            if m != came and m not in seen:
                for p in self.paths(m, n, stop, seen | {m}):
                    yield [n, *p]

    def acyclic(self):
        """AC-correctness. A cycle of a switching passes through a wire."""
        for (w, p), n in self.ends.items():
            if p:
                m = self.wire(n)
                if any(True for _ in self.paths(self.up[n], n, {m}, {n, self.up[n]})):
                    return False
        return True

    def tops(self, x, ws):
        """The roots other than x of the substructure on the wires ws: maximal witnesses."""
        out = []

        def visit(n):
            if n == x:
                return
            if not self.switched(n) and self.wires[n] <= ws:
                out.append(n)
                return
            for m in self.down[n]:
                visit(m)
        for n in self.kind:
            if self.up[n] is None:
                visit(n)
        return out

    def outside(self, x, ws):
        """A switching path that leaves the substructure and comes back at another root."""
        tops = set(self.tops(x, ws)) | {x}
        for n in tops:
            if self.up[n] is not None:
                for p in self.paths(self.up[n], n, tops - {n}, {n, self.up[n]}):
                    return p[:-1]
        return None

    def kingdom(self, x):
        """Wires of the smallest subnet with root x."""
        ws = set(self.wires[x])
        while (p := self.outside(x, ws)) is not None:
            new = ws.union(*(self.wires[n] for n in p))
            assert new != ws
            ws = new
        return frozenset(ws)

    def empire(self, x):
        """Nodes of the contiguous empire of x (Definition 43)."""
        seen = set()

        def close(todo):
            todo = list(todo)
            while todo:
                n = todo.pop()
                if n not in seen:
                    seen.add(n)
                    todo += self.down[n]
                    if self.kind[n] == 'end':
                        todo.append(self.wire(n))

        def enters(y):
            if self.up[y] is None:
                return False
            bad = set(self.down[y])
            for p in self.paths(x, None, {y}, {x} | bad):
                if len(p) > 1 and p[-2] == self.up[y]:
                    return True
            return False

        close([x])
        while True:
            old = len(seen)
            for y in self.kind:
                kids = self.down[y]
                if y in seen or not kids or x in kids:
                    continue
                inside = [m in seen for m in kids]
                if all(inside) or any(inside) and (not self.switched(y) or enters(y)):
                    close([y])
            if len(seen) == old:
                return seen


# The reductions

def rename(t, f):
    if t is None:
        return None
    if t[0] == 'L':
        return 'L', tuple(f(w) for w in t[1])
    if t[0] == 'D':
        return 'D', rename(t[1], f), rename(t[2], f)
    return 'C', tuple((rename(a, f), rename(b, f)) for a, b in t[1])


def wires(t):
    if t is None:
        return set()
    if t[0] == 'L':
        return set(t[1])
    if t[0] == 'D':
        return wires(t[1]) | wires(t[2])
    return set().union(*(wires(a) | wires(b) for a, b in t[1]))


def double(t, ws):
    """Two copies of every maximal witness on the wires ws."""
    if t is None:
        return None
    if t[0] == 'L':
        return 'L', tuple(v for w in t[1] for v in ([(w, 0), (w, 1)] if w in ws else [w]))
    if t[0] == 'D':
        return 'D', double(t[1], ws), double(t[2], ws)
    out = []
    for a, b in t[1]:
        if wires(a) | wires(b) <= ws:
            out += [(rename(a, lambda w: (w, i)), rename(b, lambda w: (w, i))) for i in (0, 1)]
        else:
            out.append((double(a, ws), double(b, ws)))
    return 'C', tuple(out)


def drop(t, ws):
    """Delete the subtrees on ws. A witness must go as a whole."""
    if t is None:
        return None
    if t[0] == 'L':
        left = tuple(w for w in t[1] if w not in ws)
        return ('L', left) if left else None
    if t[0] == 'D':
        a, b = drop(t[1], ws), drop(t[2], ws)
        return ('D', a, b) if a or b else None
    out = []
    for a, b in t[1]:
        c, d = drop(a, ws), drop(b, ws)
        assert bool(c) == bool(d)
        if c:
            out.append((c, d))
    return ('C', tuple(out)) if out else None


def plug(t, f, x, p, new):
    """Replace the end (x, p) by the sum new."""
    if t is None:
        return None
    if t[0] == 'L':
        if (f > 0) != p or x not in t[1]:
            return t
        return 'L', tuple(v for w in t[1] for v in (new if w == x else (w,)))
    if t[0] == 'D':
        return 'D', plug(t[1], f[1], x, p, new), plug(t[2], f[2], x, p, new)
    return 'C', tuple((plug(a, f[1], x, p, new), plug(b, f[2], x, p, new)) for a, b in t[1])


def positive(c):
    """Put the positive term first: a negated atom or a conjunction."""
    f, l, r = c
    if isinstance(f, int) and f < 0 or not isinstance(f, int) and f[0] == '&':
        return c
    return dual(f), r, l


def everywhere(s, i, tree_map, cuts):
    """Apply a map to all roots and to the cuts other than i, and add cuts."""
    return State(s.seq, tuple(tree_map(f, t) for f, t in zip(s.seq, s.roots)),
                 tuple((f, tree_map(f, l), tree_map(dual(f), r))
                       for j, (f, l, r) in enumerate(s.cuts) if j != i) + cuts)


def contract(s, i, first, ws):
    """Proposition 58 with the witness first against the rest and the subnet on ws."""
    f, l, r = positive(s.cuts[i])
    one = l[0], (l[1][first],)
    rest = l[0], l[1][:first] + l[1][first+1:]
    assert wires(r) <= ws and not wires(l) & ws
    copy = [rename(r, lambda w, k=k: (w, k) if w in ws else w) for k in (0, 1)]
    return everywhere(s, i, lambda _, t: double(t, ws), ((f, one, copy[0]), (f, rest, copy[1])))


def logical(s, i, delete=None):
    """Propositions 56, 57 and 59 for a cut with one positive witness."""
    f, l, r = positive(s.cuts[i])
    if isinstance(f, int):
        x, = l[1]
        return everywhere(s, i, lambda g, t: plug(t, g, x, True, r[1]), ())
    (a, b), = l[1]
    if r[1] and r[2]:
        return everywhere(s, i, lambda _, t: t, ((f[1], a, r[1]), (f[2], b, r[2])))
    k = 0 if r[1] else 1
    if delete is None:
        g = Graph(s)
        c = positive(s.cuts[i]) != s.cuts[i]
        ce = g.empire(g.place['cut', i, int(c), 0, 1-k])
        delete = set().union(*(g.wires[n] for n in ce))
    st = everywhere(s, i, lambda _, t: drop(t, delete), ((f[1+k], (a, b)[k], r[1+k]),))
    cuts = []
    for h, u, v in st.cuts:
        assert bool(u) == bool(v)
        if u:
            cuts.append((h, u, v))
    return st._replace(cuts=tuple(cuts))


def moves(s, i):
    """The reductions of cut i in the strategy of Lemma 60. A contraction returns the
    states in which the cut on the remaining witnesses comes first."""
    f, l, r = positive(s.cuts[i])
    if len(l[1]) == 1:
        yield logical(s, i)
        return
    g = Graph(s)
    c = int(positive(s.cuts[i]) != s.cuts[i])
    ws = g.kingdom(g.place['cut', i, 1-c])
    tops = [g.place['cut', i, c, k] for k in range(len(l[1]))]
    below = [g.kingdom(n) for n in tops]
    for k in range(len(tops)):
        if not any(g.wires[tops[k]] <= below[j] for j in range(len(tops)) if j != k):
            yield contract(s, i, k, ws)


def lowest(s):
    """Cuts whose kingdom contains no other cut."""
    if len(s.cuts) == 1:
        return [0]
    g = Graph(s)
    cs = [g.place['cut', i] for i in range(len(s.cuts))]
    ks = [g.kingdom(c) for c in cs]
    return [i for i in range(len(cs)) if not any(
        g.wires[cs[j]] <= ks[i] for j in range(len(cs)) if j != i)]


def key(s):
    """The state up to the order of sums. Wires are renamed in reading order."""
    def shape(t):
        if t is None:
            return ()
        if t[0] == 'L':
            return 'L', len(t[1])
        if t[0] == 'D':
            return 'D', shape(t[1]), shape(t[2])
        return 'C', tuple(sorted((shape(a), shape(b)) for a, b in t[1]))
    seen = {}

    def visit(t):
        if t is None:
            return None
        if t[0] == 'L':
            return 'L', tuple(sorted(seen.setdefault(w, len(seen)) for w in t[1]))
        if t[0] == 'D':
            return 'D', visit(t[1]), visit(t[2])
        ws = sorted(t[1], key=lambda w: (shape(w[0]), shape(w[1])))
        return 'C', tuple((visit(a), visit(b)) for a, b in ws)
    return tuple(map(visit, s.roots)), tuple((f, visit(l), visit(r)) for f, l, r in s.cuts)


def normal_forms(s, check=lambda s: None, limit=2000):
    """All cut-free results of the strategy. The choices are a lowest cut and a highest
    witness. Return None at the limit on states."""
    seen, out, todo = set(), {}, [s]
    while todo:
        s = todo.pop()
        k = key(s)
        if k in seen:
            continue
        if len(seen) >= limit:
            return None
        seen.add(k)
        check(s)
        if not s.cuts:
            out[k] = proof(s)
            continue
        for i in lowest(s):
            todo += moves(s, i)
    return list(out.values())


def subnets(g, x, avoid):
    """All subnets with root x that avoid some wires, as sets of wires."""
    base = g.kingdom(x)
    free = [w for w, p in g.ends if p and w not in base and w not in avoid]
    for n in range(len(free)+1):
        for more in combinations(free, n):
            ws = base | set(more)
            if g.outside(x, ws) is None:
                yield frozenset(ws)


def all_forms(s, check=lambda s: None, limit=5000):
    """Results of arbitrary sequences of reductions. Every subnet may be copied.
    Weakening deletes the contiguous empire."""
    seen, out, todo = set(), {}, [s]
    while todo:
        s = todo.pop()
        k = key(s)
        if k in seen:
            continue
        if len(seen) >= limit:
            return None
        seen.add(k)
        check(s)
        if not s.cuts:
            out[k] = proof(s)
            continue
        for i in range(len(s.cuts)):
            f, l, r = positive(s.cuts[i])
            if len(l[1]) == 1:
                todo.append(logical(s, i))
                continue
            g = Graph(s)
            c = int(positive(s.cuts[i]) != s.cuts[i])
            for ws in subnets(g, g.place['cut', i, 1-c], wires(l)):
                todo += [contract(s, i, n, ws) for n in range(len(l[1]))]
    return list(out.values())
