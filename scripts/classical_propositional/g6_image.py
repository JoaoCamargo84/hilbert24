"""G6 recognition on an Annals proof over a specified unit-free sequent.

The input is promised to satisfy Hughes's conditions. The colouring is
irrelevant to the test once that promise is established. Occurrences use
lkstar.py's nonzero signed integers and ('&' or '|', left, right) nodes.
sites[v] is (root_index, child_bit, ...). The edges are pairs of vertex
indices, with no orientation. Names of atoms do not identify occurrences.
"""
from typing import NamedTuple


class Recognition(NamedTuple):
    covers: bool
    join_ok: bool

    @property
    def lkstar(self):
        return self.covers and self.join_ok

    @property
    def weak_and_full(self):
        return self.join_ok


class MixRecognition(NamedTuple):
    image: Recognition
    vertices: int
    joins: int
    has_conj: bool

    @property
    def lkstar_mixes(self):
        """Exact count for every LK* realization, None outside the image."""
        if self.image.lkstar:
            return self.vertices // 2 - self.joins - 1
        return None

    @property
    def lkstar_mixfree(self):
        return self.lkstar_mixes == 0

    @property
    def weak_and_full_mixfree(self):
        return self.image.join_ok and (self.has_conj or self.vertices == 2)


def _components(left, right, adj):
    count, ok = 0, True
    # Explore the entire induced graph, including same-side edges.
    vertices = left + right
    unseen = bytearray(len(adj))
    on_left = bytearray(len(adj))
    for x in vertices:
        unseen[x] = 1
    for x in left:
        on_left[x] = 1
    for start in vertices:
        if not unseen[start]:
            continue
        count += 1
        unseen[start] = 0
        stack = [start]
        a, b = [], []
        while stack:
            x = stack.pop()
            (a if on_left[x] else b).append(x)
            for y in vertices:
                if adj[x][y] and unseen[y]:
                    unseen[y] = 0
                    stack.append(y)
        if not a or not b or any(not adj[x][y] for x in a for y in b):
            ok = False
    return count, ok


def _join_ok(left, right, adj):
    """Original G6 component predicate."""
    return _components(left, right, adj)[1]


def recognize_mix(sequent, sites, edges):
    """Compute the G6 tests and Mix criteria on a genuine Annals proof.

    Each occurrence with s vertices needs at most s² + floor(s²/4)
    adjacency reads. The traversal also visits all unhit formula nodes.
    See docs/classical/propositional/image.md for the time and space bounds.
    """
    sequent = tuple(sequent)
    n = len(sites)
    if not n:
        raise ValueError("an Annals proof has a nonempty source")
    adj = [bytearray(n) for _ in range(n)]
    for x, y in edges:
        if not (0 <= x < n and 0 <= y < n and x != y):
            raise ValueError("invalid edge")
        adj[x][y] = adj[y][x] = 1
    roots = [[] for _ in sequent]
    for x, path in enumerate(sites):
        if not path or not 0 <= path[0] < len(roots):
            raise ValueError("invalid root")
        roots[path[0]].append(x)
    work = [(a, group, 1) for a, group in zip(sequent, roots)]
    ok, joins, has_conj = True, 0, False
    while work:
        a, xs, depth = work.pop()
        if isinstance(a, int):
            if a == 0 or any(len(sites[x]) != depth for x in xs):
                raise ValueError("invalid literal or leaf path")
            continue
        op, l, r = a
        if op not in ("&", "|"):
            raise ValueError("unknown connective")
        left, right = [], []
        for x in xs:
            if depth >= len(sites[x]) or sites[x][depth] not in (0, 1):
                raise ValueError("invalid branch")
            (left if sites[x][depth] == 0 else right).append(x)
        if op == "&":
            has_conj = True
            count, valid = _components(left, right, adj)
            joins += count
            ok = ok and valid
        work.append((l, left, depth + 1))
        work.append((r, right, depth + 1))
    return MixRecognition(Recognition(all(roots), ok), n, joins, has_conj)


def recognize(sequent, sites, edges):
    """The original two G6 conditions."""
    return recognize_mix(sequent, sites, edges).image


def mix_from_cp_key(sequent, cp):
    """Adapt scripts.classical_propositional.lkstar.cp_key, keeping repeated pairs and isolated ends."""
    labels, edges = cp
    sites = [p for pair in labels for p in pair]

    def vertex(t):
        return 2 * (abs(t) - 1) + int(t < 0)

    return recognize_mix(sequent, sites, ((vertex(x), vertex(y)) for x, y in edges))


def from_cp_key(sequent, cp):
    return mix_from_cp_key(sequent, cp).image
