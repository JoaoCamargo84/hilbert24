"""Atomic cuts on unit-free Annals proofs. See docs/classical/propositional/cut-elimination.md.

A site is a tuple (root, branch, ...). Branches 0 and 1 select children.
The two residual contexts are concatenated, keeping even unhit roots.
"""
from itertools import combinations
from typing import NamedTuple


class Proof(NamedTuple):
    seq: tuple
    site: dict
    mate: dict
    edges: frozenset

    def rename(self, f):
        return Proof(self.seq, {f[u]: s for u, s in self.site.items()},
                     {f[u]: f[v] for u, v in self.mate.items()},
                     frozenset(frozenset(f[u] for u in e) for e in self.edges))

    def fibre(self, x):
        return [u for u, s in self.site.items() if s[0] == x]


def cut(x, a, y, b, *, copy=1, symmetric=False):
    """copy selects the duplicated side. When both roots are unused it
    selects the discarded side. symmetric is the negative control only.
    Output IDs record (side, old vertex, index in the opposite cut fibre).
    """
    assert copy in (0, 1) and isinstance(x.seq[a], int) and x.seq[a] == -y.seq[b]
    sides = x, y
    roots = a, b
    fibres = x.fibre(a), y.fibre(b)
    seq = x.seq[:a] + x.seq[a+1:] + y.seq[:b] + y.seq[b+1:]
    site, mate = {}, {}
    keep = (not fibres[copy] and bool(fibres[1-copy]))
    erase = (1-copy if keep else copy) if not all(fibres) else None
    for s, p in enumerate(sides):
        if s == erase:
            continue
        for u, (r, *path) in p.site.items():
            if r == roots[s]:
                continue
            linked = p.mate[u] in fibres[s]
            indices = (fibres[1-s] if erase is None and (linked or s == copy or symmetric)
                       else [None])
            for i in indices:
                key = s, u, i
                site[key] = (r - int(r > roots[s]) + s * (len(x.seq)-1), *path)
                mate[key] = ((1-s, sides[1-s].mate[i], p.mate[u]) if linked
                             else (s, p.mate[u], i))
    edges = set()
    for u, v in combinations(site, 2):
        s, p, i = u
        t, q, j = v
        if s == t and (i == j or (s != copy and not symmetric)):
            if frozenset((p, q)) in sides[s].edges:
                edges.add(frozenset((u, v)))
    return Proof(seq, site, mate, frozenset(edges))
