"""The Lean data of the Mix-free LK* proofs with at most three links.

Writes Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarAgreementProofs*.lean. The proofs are over one atom, use every
leaf, and their formulas have at most two nested connectives. They are grouped by their contexts,
in the order in which Lean goes through all contexts. Lean checks that the list is complete.
"""
from collections import defaultdict
from pathlib import Path
import sys

if __package__:
    from . import check_g8h as c, hughes_cut as h
else:
    import check_g8h as c
    import hughes_cut as h


def shallow(n):
    if n == 0:
        return [-1, 1]
    less = shallow(n-1)
    return [(o, a, b) for o in '&|' for a in less for b in less]+[-1, 1]


ORDER = {f: i for i, f in enumerate(shallow(2))}


def derivation(g, names):
    """A derivation without Mix, as in export_g8h.py. A disjunction may have one side
    without links in a copy; then the rule for the other side is used."""
    near = defaultdict(set)
    for e in g.edges:
        for u in e:
            near[u] |= e-{u}

    def block(ts):
        new, out = {min(ts)}, set()
        while new:
            out |= new
            new = {v for u in new for v in near[u] if v in ts}-out
        return out

    def part(root, k):
        z, f, ts = root
        return (k, *z), f[1+k], {u: p[1:] for u, p in ts.items() if p[0] == k}

    def linked(roots, start):
        seen, new = set(), {start}
        while new:
            seen |= new
            ends = {g.mate[u] for k in seen for u in roots[k][2]}
            new = {k for k, r in enumerate(roots) if ends & r[2].keys()}-seen
        return seen

    def go(roots):
        for k, (z, f, ts) in enumerate(roots):
            rest = roots[:k]+roots[k+1:]
            if not h.literal(f) and f[0] == '|':
                a, b = part(roots[k], 0), part(roots[k], 1)
                if not b[2]:
                    return 'inl', z, b[1], go([*rest, a])
                if not a[2]:
                    return 'inr', z, a[1], go([*rest, b])
                return 'par', z, go([*rest, a, b])
            first = {min(ts)} if h.literal(f) else block(ts)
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


def groups():
    """The proofs with one, two and three links, by their contexts."""
    out = {1: defaultdict(list), 2: defaultdict(list), 3: defaultdict(list)}
    for g in c.proofs(3, 2):
        order = sorted(range(len(g.seq)), key=lambda i: ORDER[g.seq[i]])
        names = [None]*len(order)
        for d, i in enumerate(order):
            names[i] = (d,)
        out[c.links(g)][tuple(g.seq[i] for i in order)].append(derivation(g, names))
    key = lambda F: [ORDER[f] for f in F]+[len(ORDER)]
    return {n: sorted(gs.items(), key=lambda r: key(r[0])) for n, gs in out.items()}


def formula(f, nested=True):
    if h.literal(f):
        return 'p' if f > 0 else 'n'
    s = f'{"conj" if f[0] == "&" else "disj"} {formula(f[1])} {formula(f[2])}'
    return f'({s})' if nested else s


def addr(z):
    return '['+','.join(map(str, z))+']'


def flat(t):
    if t[0] == 'ax':
        return f'ax {addr(t[1])} {addr(t[2])}'
    if t[0] in ('inl', 'inr'):
        return f'{t[0]} {formula(t[2])} {addr(t[1])} ({flat(t[3])})'
    return ' '.join([t[0], addr(t[1]), *(f'({flat(u)})' for u in t[2:])])


def wrap(s, column):
    """Break a term at the blanks before brackets so that every line fits."""
    out, line = [], ' '*column
    words = s.split(' ')
    for k, w in enumerate(words):
        if len(line)+len(w)+1 > 98 and line.strip():
            out.append(line.rstrip())
            line = ' '*(column+2)
        line += w+' '
    return '\n'.join([*out, line.rstrip()])


HEAD = '''import ProofsWithoutSyntax.{imports}

/-! # Mix-free proofs with {what}

This file is written by `scripts/export_g8k.py`. -/

namespace PWS.LKStar.Hughes.Census

open PWS.LKStar.Formula Eval
open Perm (Addr PT)
'''

SHORT = '''
abbrev p : Formula := lit 0 false
abbrev n : Formula := lit 0 true
abbrev ax (x y : Addr) : PT := .ax x y 0
abbrev par (x : Addr) (t : PT) : PT := .un .or₂ x t
abbrev inl (B : Formula) (x : Addr) (t : PT) : PT := .un (.or₀ B) x t
abbrev inr (A : Formula) (x : Addr) (t : PT) : PT := .un (.or₁ A) x t
abbrev con (x : Addr) (t : PT) : PT := .un .ctr x t
abbrev tens (x : Addr) (t u : PT) : PT := .and x t u
'''


def bunch(name, gs):
    rows = []
    for F, ts in gs:
        rows.append(wrap('(['+', '.join(formula(f, False) for f in F)+'],[', 2)+'\n' +
                    ',\n'.join(wrap(flat(t), 4) for t in ts)+'])')
    return f'\ndef {name} : List Bunch := [\n'+',\n'.join(rows)+']\n'


def contexts(m):
    """All contexts with at most m leaves, in the order of `packs span (shallow 2) m`."""
    fs = list(ORDER)

    def leaves(f):
        return 1 if h.literal(f) else leaves(f[1])+leaves(f[2])

    size = [leaves(f) for f in fs]

    def go(i, m):
        if i == len(fs):
            yield ()
            return
        if size[i] <= m:
            for rest in go(i, m-size[i]):
                yield (fs[i], *rest)
        yield from go(i+1, m)

    return list(go(0, m))


NAME = 'LKStarAgreementProofs'
END = '\nend PWS.LKStar.Hughes.Census\n'
STEP, PART = 200, 4


def modules():
    """The names and the texts of the modules. Two chains of imports let at most two of the
    modules with three links run at the same time."""
    gs = groups()
    yield NAME, (HEAD.format(imports='LKStarAgreementWalk', what='one or two links')+SHORT +
                 bunch('ones', gs[1])+bunch('twos', gs[2]) +
                 '''
theorem walked_one : Walked 1 (pools 1) ones := walk_spec (by decide +kernel)

theorem walked_two : Walked 2 (pools 2) twos := walk_spec (by decide +kernel)
'''+END)
    three, all_ = dict(gs[3]), contexts(6)
    assert set(three) <= set(all_)
    starts = range(0, len(all_), STEP)
    count = -(-len(starts)//PART)
    for k in range(count):
        text = HEAD.format(imports=NAME+(str(k-2) if k > 1 else ''),
                           what=f'three links, part {k} of {count}')
        for a in starts[k*PART:(k+1)*PART]:
            last = a == starts[-1]
            piece = f'((pools 3).drop {a})'+('' if last else f'.take {STEP}')
            text += bunch(f'part{a//STEP}', [(F, three[F]) for F in all_[a:a+STEP] if F in three])
            text += (f'\ntheorem walked{a//STEP} : Walked 3 ({piece}) part{a//STEP} :=\n'
                     '  walk_spec (by decide +kernel)\n')
        yield NAME+str(k), text+END


def main():
    root = Path(__file__).resolve().parents[2] / 'Logics/Classical/Propositional/ProofsWithoutSyntax'
    for name, text in modules():
        (root/f'{name}.lean').write_text(text, encoding='utf-8', newline='\n')


if __name__ == '__main__':
    main()
