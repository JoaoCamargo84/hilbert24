"""The Lean data of the Mix-free cuts in the sample `mixfree` of check_g8h.py.

Prints Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarHughesSample.lean. Every input is written as a derivation,
which the kernel checks. The list has the cut formulas whose first literal is p. Lean adds
the cuts with p and its dual exchanged.
"""
from collections import defaultdict
from itertools import product
import sys

if __package__:
    from . import check_g8h as c, hughes_cut as h
    from .compound_cut import dual
else:
    import check_g8h as c
    import hughes_cut as h
    from compound_cut import dual


def derivation(g, names):
    """A derivation without Mix of a proof that uses every leaf. The roots get the given
    addresses, with the first digit last."""
    near = defaultdict(set)
    for e in g.edges:
        for u in e:
            near[u] |= e-{u}

    def blocks(ts):
        """The components of a set of tokens."""
        out, rest = [], sorted(ts)
        while rest:
            new, block = {rest[0]}, set()
            while new:
                block |= new
                new = {v for u in new for v in near[u] if v in ts}-block
            out.append(block)
            rest = [u for u in rest if u not in block]
        return out

    def part(root, k):
        z, f, ts = root
        return (k, *z), f[1+k], {u: p[1:] for u, p in ts.items() if p[0] == k}

    def linked(roots, start):
        """The roots that hang together with one of them."""
        seen, new = set(), {start}
        while new:
            seen |= new
            ends = {g.mate[u] for k in seen for u in roots[k][2]}
            new = {k for k, r in enumerate(roots) if ends & r[2].keys()}-seen
        return seen

    def go(roots):
        for k, (z, f, ts) in enumerate(roots):
            rest = roots[:k]+roots[k+1:]
            assert ts, 'a leaf is not used'
            if not h.literal(f) and f[0] == '|':
                return 'par', z, go([*rest, part(roots[k], 0), part(roots[k], 1)])
            first = {min(ts)} if h.literal(f) else blocks(ts)[0]
            if len(first) < len(ts):
                return 'con', z, go(rest+[((d, *z), f, {u: p for u, p in ts.items()
                                                       if (u in first) == (d == 2)})
                                          for d in (2, 3)])
        for k, (z, f, ts) in enumerate(roots):
            if not h.literal(f):
                parts = [part(roots[k], 0), part(roots[k], 1), *roots[:k], *roots[k+1:]]
                left = linked(parts, 0)
                if 1 not in left:
                    return 'tens', z, *(go([r for i, r in enumerate(parts)
                                            if (i in left) == side]) for side in (True, False))
        (a, f, _), (b, _, _) = roots
        return ('ax', a, b) if f > 0 else ('ax', b, a)

    return go([(z, f, {u: g.site[u][1:] for u in g.fibre(i)})
               for i, (z, f) in enumerate(zip(names, g.seq))])


def first(f):
    return f if h.literal(f) else first(f[1])


def sample():
    """The cut formulas f with the left and the right inputs. The cuts are the pairs with at
    most four links in all."""
    roots = defaultdict(list)
    for g in c.proofs(3, 2):
        for i in c.occurrences(g):
            roots[g.seq[i]].append((g, i))
    for f in roots:
        if not h.literal(f) and f[0] == '|' and first(f) > 0 and dual(f) in roots:
            pairs = [(x, y) for x, y in product(roots[f], roots[dual(f)])
                     if c.links(x[0])+c.links(y[0]) <= 4]
            if pairs:
                yield f, *([r for r in side if r in used] for side, used in zip(
                    (roots[f], roots[dual(f)]), zip(*pairs)))


def ports(g, i, port, others):
    """Addresses with the cut formula at the root i of g."""
    others = iter(others)
    return [(port,) if k == i else (next(others),) for k in range(len(g.seq))]


def formula(f):
    if h.literal(f):
        return 'p' if f > 0 else 'n'
    return f'({"conj" if f[0] == "&" else "disj"} {formula(f[1])} {formula(f[2])})'


def flat(t):
    """A derivation in Lean."""
    parts = ['['+','.join(map(str, x))+']' for x in (t[1:] if t[0] == 'ax' else t[1:2])]
    return ' '.join([t[0], *parts, *(f'({flat(u)})' for u in t[2:] if t[0] != 'ax')])


def lines(t, column, after):
    """The same with the second premise on a new line if it does not fit, for a term that
    starts at this column with so many characters after it."""
    if column+len(flat(t))+after <= 100:
        return flat(t)
    head = f'{t[0]} [{",".join(map(str, t[1]))}] '
    if len(t) == 3:
        return f'{head}({lines(t[2], column+len(head)+1, after+1)})'
    return f'{head}({flat(t[2])})\n        ({lines(t[3], 9, after+1)})'


HEAD = '''import ProofsWithoutSyntax.LKStarHughesVerdict

/-!
# A sample of small Mix-free cuts

This file is printed by `scripts/export_g8h.py`. The inputs are Mix-free proofs over one
atom that use every leaf. Their formulas have at most two nested connectives, the cut
formula is a disjunction, and there are at most four links in all.
-/

namespace PWS.LKStar.Hughes.Sample

open PWS.LKStar.Formula
open Perm (Addr PT)

abbrev p : Formula := lit 0 false
abbrev n : Formula := lit 0 true
abbrev ax (x y : Addr) : PT := .ax x y 0
abbrev par (x : Addr) (t : PT) : PT := .un .or₂ x t
abbrev con (x : Addr) (t : PT) : PT := .un .ctr x t
abbrev tens (x : Addr) (t u : PT) : PT := .and x t u

/-- The cut formulas with first literal p, each with the left and the right inputs. The cut
formula is the root [0] of the left inputs and its dual the root [1] of the right ones. -/
def inputs : List (Formula × List PT × List PT) := [
'''

TAIL = ''']

end PWS.LKStar.Hughes.Sample
'''


def text():
    groups = []
    for f, xs, ys in sample():
        sides = [',\n'.join('    '+lines(derivation(g, ports(g, i, port, others)), 4, 1)
                            for g, i in side)
                 for side, port, others in ((xs, 0, (5, 6, 7)), (ys, 1, (2, 3, 4)))]
        groups.append(f'  ({formula(f)[1:-1]},[\n{sides[0]}],[\n{sides[1]}])')
    return HEAD+',\n'.join(groups)+TAIL


if __name__ == '__main__':
    sys.stdout.reconfigure(encoding='utf-8', newline='\n')
    print(text(), end='')
