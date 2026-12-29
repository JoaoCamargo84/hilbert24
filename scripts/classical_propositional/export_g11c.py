"""The Lean data of all Mix-free proofs with at most three links.

Prints Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG11CutSmall.lean. The proofs are those of `proofs(3, 2)` in
check_g8h.py, each written as a derivation. They are grouped by the number of links and by
the formulas of the roots. The groups have the order in which Lean lists the contexts.
"""
from collections import defaultdict
import sys

if __package__:
    from . import check_g8h as c, export_g8h as e
else:
    import check_g8h as c
    import export_g8h as e

SIZE = 60


def derivation(g, names):
    """A derivation without Mix. Unlike `derivation` in export_g8h.py it can introduce an
    unused disjunct, because two copies of a formula may use different leaves."""
    near = defaultdict(set)
    for e_ in g.edges:
        for u in e_:
            near[u] |= e_-{u}

    def block(ts):
        """The component of the first token."""
        new, out = {min(ts)}, set()
        while new:
            out |= new
            new = {v for u in new for v in near[u] if v in ts}-out
        return out

    def part(root, k):
        z, f, ts = root
        return (k, *z), f[1+k], {u: p[1:] for u, p in ts.items() if p[0] == k}

    def linked(roots):
        """The roots that hang together with the first one."""
        seen, new = set(), {0}
        while new:
            seen |= new
            ends = {g.mate[u] for k in seen for u in roots[k][2]}
            new = {k for k, r in enumerate(roots) if ends & r[2].keys()}-seen
        return seen

    def go(roots):
        for k, (z, f, ts) in enumerate(roots):
            rest = roots[:k]+roots[k+1:]
            if not c.h.literal(f) and f[0] == '|':
                a, b = part(roots[k], 0), part(roots[k], 1)
                if not b[2]:
                    return 'inl', z, f[2], go([*rest, a])
                if not a[2]:
                    return 'inr', z, f[1], go([*rest, b])
                return 'par', z, go([*rest, a, b])
            first = {min(ts)} if c.h.literal(f) else block(ts)
            if len(first) < len(ts):
                return 'con', z, go(rest+[((d, *z), f, {u: p for u, p in ts.items()
                                                       if (u in first) == (d == 2)})
                                          for d in (2, 3)])
        for k, (z, f, ts) in enumerate(roots):
            if not c.h.literal(f):
                parts = [part(roots[k], 0), part(roots[k], 1), *roots[:k], *roots[k+1:]]
                left = linked(parts)
                if 1 not in left:
                    return 'tens', z, *(go([r for i, r in enumerate(parts)
                                            if (i in left) == side]) for side in (True, False))
        (a, f, _), (b, _, _) = roots
        return ('ax', a, b) if f > 0 else ('ax', b, a)

    return go([(z, f, {u: g.site[u][1:] for u in g.fibre(i)})
               for i, (z, f) in enumerate(zip(names, g.seq))])


def flat(t):
    """A derivation in Lean."""
    def address(x):
        return '['+','.join(map(str, x))+']'
    if t[0] == 'ax':
        return f'ax {address(t[1])} {address(t[2])}'
    if t[0] in ('inl', 'inr'):
        return f'{t[0]} {address(t[1])} {e.formula(t[2])} ({flat(t[3])})'
    return ' '.join([t[0], address(t[1]), *(f'({flat(u)})' for u in t[2:])])


def lines(text, column):
    """Break a term at the brackets of its last premises if it is too long."""
    if column+len(text) <= 98:
        return text
    cut = max((i for i in range(20, 98-column) if text[i:i+2] == ' ('), default=None)
    return text[:cut]+'\n        '+lines(text[cut+1:], 8)


def shallow(n):
    """The formulas with at most n nested connectives, in the order of Lean."""
    out = [-1, 1]
    for _ in range(n):
        out = [(k, a, b) for k in '&|' for a in out for b in out]+[-1, 1]
    return out


def groups():
    """The rows (roots, proofs) for every number of links."""
    place = {f: i for i, f in enumerate(shallow(2))}
    out = defaultdict(lambda: defaultdict(list))
    for g in c.proofs(3, 2):
        order = sorted(range(len(g.seq)), key=lambda i: place[g.seq[i]])
        names = [(order.index(i),) for i in range(len(order))]
        out[c.links(g)][tuple(place[g.seq[i]] for i in order)].append(derivation(g, names))
    # A context with more copies of an earlier formula comes first, so the end counts as last.
    last = len(place)
    for n in sorted(out):
        yield n, [([list(place)[i] for i in k], out[n][k])
                  for k in sorted(out[n], key=lambda k: (*k, last))]


HEAD = '''import ProofsWithoutSyntax.LKStarHughesSample

/-!
# All Mix-free proofs with at most three links

This file is printed by `scripts/export_g11c.py`. It has a derivation for every Mix-free proof
over one atom with at most three links that uses every leaf and whose formulas have at most
two nested connectives, up to isomorphism and the order of the roots. Every row has the
formulas of the roots and the derivations. The root number k has the address [k].
-/

namespace PWS.LKStar.Hughes.Small

open PWS.LKStar.Formula
open Perm (Addr PT)
open Sample (p n ax par con tens)

abbrev inl (x : Addr) (B : Formula) (t : PT) : PT := .un (.or₀ B) x t
abbrev inr (x : Addr) (A : Formula) (t : PT) : PT := .un (.or₁ A) x t

abbrev Rows := List (List Formula × List PT)
'''


def text():
    out = [HEAD]
    for n, rows in groups():
        names = []
        for k in range(0, len(rows), SIZE):
            names.append(f'rows{n}{chr(97+len(names))}')
            body = ',\n'.join(
                f'  ([{",".join(e.formula(f).removeprefix("(").removesuffix(")") if not c.h.literal(f) else e.formula(f) for f in fs)}],[\n'
                + ',\n'.join('    '+lines(flat(t), 4) for t in ts)+'])' for fs, ts in rows[k:k+SIZE])
            out.append(f'def {names[-1]} : Rows := [\n{body}]\n')
        out.append(f'/-- The proofs with {n} link{"s"*(n > 1)}. -/\ndef rows{n} : Rows := '
                   f'{" ++ (".join(names)}{")"*(len(names)-1)}\n')
    return '\n'.join(out)+'\nend PWS.LKStar.Hughes.Small\n'


if __name__ == '__main__':
    sys.stdout.reconfigure(encoding='utf-8', newline='\n')
    print(text(), end='')
