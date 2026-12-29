"""Reproducible occurrence-model checks for G5e (docs/classical/propositional/experiments.md).

Run from the repository root:  python -B scripts/classical_propositional/check_g5e.py

The model of scripts/classical_propositional/lk_weak.py names occurrences by identifiers, so address
transport is not checked here; the Lean development proves it. This script follows
the strategy of Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarFNorm.lean on explicit derivations:

* E, one layer per step, on compound identities with negative literals;
* contraction of a disjunction: expose both copies as binary introductions by
  inverse O3 (a default rule or a weakened disjunction), apply binary D, then
  normalise the two new contractions on the disjuncts, the inner one first;
* M4 on a marked compound identity.

Every state is checked for well-formedness, the fixed conclusion, the Mix count,
the whole lax drawing up to a bijection of wires and the hub (CP‡).
"""
import itertools

import lk_weak as w

FRESH = w.Fresh('g5e')


def mixes(d):
    return w.count_rule(d, 'mix')


def check_states(states, label):
    """All states must agree on conclusion, Mix count, lax drawing and hub."""
    first = states[0]
    conc = w.conclusion(first)
    m = mixes(first)
    for name, t in [('start', first)] + list(zip(itertools.count(1), states[1:])):
        assert w.well_formed(t), (label, name)
        assert w.conclusion(t) == conc, (label, name, 'conclusion')
        assert mixes(t) == m, (label, name, 'mix count')
        assert w.iso(w.lax(first), w.lax(t)), (label, name, 'lax drawing')
        assert w.cp_iso(first, t), (label, name, 'hub')
    return len(states)


# --------------------------------------------------------------------------- E

def e_layer(d):
    """One E step on the first compound identity, as in Rule.eConj / Rule.eDisj."""
    for path, x in w.positions(d):
        if x[0] == 'ax' and x[3][0] != 'lit':
            return w.replace(d, path, w.eta_step(x, FRESH))
    return None


def e_normalise(d):
    states = [d]
    while True:
        n = e_layer(states[-1])
        if n is None:
            return states
        states.append(n)


# --------------------------------------------------------------------------- expose and D

def expose(d, occ):
    """Bring the creator of `occ` to the root as a binary introduction (inverse O3).
    Positions are irrelevant to the drawing in this model; Lean moves it by rotations
    and O1 (`expose`)."""
    path = w.find_creator(d, occ)
    node = w.at(d, path)
    rest = w.replace(d, path, node[-1]) if path else node[-1]
    if node[0] == 'or2':
        return ('or2', occ, node[2], node[3], rest)
    if node[0] == 'or0':
        b = FRESH()
        return ('or2', occ, node[2], b, ('W', b, node[3], rest))
    if node[0] == 'or1':
        a = FRESH()
        return ('or2', occ, a, node[3], ('W', a, node[2], rest))
    assert node[0] == 'W' and node[2][0] == 'or', node
    a, b = FRESH(), FRESH()
    return ('or2', occ, a, b, ('W', b, node[2][2], ('W', a, node[2][1], rest)))


def norm_ctr(c_node, states, wrap):
    """`normCtr`: contraction whose premise has no contraction of a disjunction."""
    _, o, i2, i3, prem = c_node
    F = w.conclusion(c_node)[o]
    if F[0] != 'or':
        return c_node
    prem = expose(prem, i2)
    states.append(wrap(('C', o, i2, i3, prem)))
    inner = expose(prem[4], i3)
    prem = prem[:4] + (inner,)
    states.append(wrap(('C', o, i2, i3, prem)))
    out = w.d_move(('C', o, i2, i3, prem), FRESH)
    states.append(wrap(out))
    # out = or2(o, n0, n1, C(n1, ..., C(n0, ..., rho)))  -- inner contraction first
    outer = out[4]
    inner_c = outer[4] if outer[0] == 'C' else None
    if inner_c is not None and inner_c[0] == 'C':
        new_inner = norm_ctr(inner_c, states, lambda t: wrap(out[:4] + (outer[:4] + (t,),)))
        outer = outer[:4] + (new_inner,)
        out = out[:4] + (outer,)
    new_outer = norm_ctr(outer, states, lambda t: wrap(out[:4] + (t,)))
    out = out[:4] + (new_outer,)
    states.append(wrap(out))
    return out


def no_disj_ctr(d):
    return all(not (x[0] == 'C' and w.conclusion(x)[x[1]][0] == 'or') for _, x in w.positions(d))


# --------------------------------------------------------------------------- instances

A_DIS = ('or', w.lit('a', False), w.lit('b'))         # ¬a ∨ b
B_CON = ('and', w.lit('c'), w.lit('d', False))        # c ∧ ¬d


def copy(kind, x, mode, side):
    """One copy of A ∨ B at occurrence x, introduced by `kind`, each present input
    supplied by a separate identity on its disjunct. The other ports of the
    identities are joined to the side context `side` by a conjunction or Mix."""
    a, b = FRESH(), FRESH()
    ia, ib = FRESH(), FRESH()

    def supply(occ, F, other):
        return ('ax', occ, other, F)

    pieces = []
    if kind == 'W':
        return ('W', x, ('or', A_DIS, B_CON), side), []
    if kind in ('or2', 'or0'):
        pieces.append(supply(a, A_DIS, ia))
    if kind in ('or2', 'or1'):
        pieces.append(supply(b, B_CON, ib))
    r = side
    for p in pieces:
        if mode == 'mix':
            r = ('mix', r, p)
        else:
            # conjoin the dual port with a fresh atom identity
            q = FRESH()
            other = [o for o in w.conclusion(p) if o not in (a, b)][0]
            z, zz = FRESH(), FRESH()
            r = ('mix', r, ('and', q, other, p, z, ('ax', z, zz, w.lit('e'))))
    if kind == 'or2':
        return ('or2', x, a, b, r), [a, b]
    if kind == 'or0':
        return ('or0', x, a, B_CON, r), [a]
    return ('or1', x, A_DIS, b, r), [b]


def contraction_instance(k2, k3, mode):
    """C_x on (¬a ∨ b) ∨ (c ∧ ¬d), copies introduced by k2 and k3, with a nonempty side
    context and repeated formulas at distinct addresses."""
    side = ('ax', FRESH(), FRESH(), A_DIS)          # a repeated formula elsewhere
    x, i2, i3 = FRESH(), FRESH(), FRESH()
    c2, _ = copy(k2, i2, mode, side)
    c3, _ = copy(k3, i3, mode, ('ax', FRESH(), FRESH(), w.lit('b')))
    return ('C', x, i2, i3, ('mix', c2, c3))


def run_contractions():
    n = 0
    kinds = ['or2', 'or0', 'or1']
    for mode in ('and', 'mix'):
        for k2, k3 in itertools.product(kinds + ['W'], repeat=2):
            if k2 == k3 == 'W':
                continue
            d = contraction_instance(k2, k3, mode)
            states = [d]
            # E-normalise first so that all identities are atomic (the Lean order
            # normalises the premise first; the drawing does not depend on it)
            es = e_normalise(d)
            states += es[1:]
            d1 = es[-1]
            out = norm_ctr(d1, states, lambda t: t)
            assert no_disj_ctr(out), (k2, k3, mode)
            n += check_states(states, (k2, k3, mode))
    return n


def run_nested():
    """Contraction of ((¬a ∨ b) ∨ (c ∧ ¬d)) ∨ e: D creates a contraction of a disjunction."""
    inner = ('or', A_DIS, B_CON)
    F = ('or', inner, w.lit('e'))
    x, i2, i3 = FRESH(), FRESH(), FRESH()

    def one(i, mode):
        u, v = FRESH(), FRESH()
        r = ('mix', ('ax', u, FRESH(), inner), ('ax', v, FRESH(), w.lit('e')))
        if mode == 'w':
            r = ('mix', ('ax', u, FRESH(), inner), ('star',))
            return ('or0', i, u, w.lit('e'), r)
        return ('or2', i, u, v, r)

    n = 0
    for m2, m3 in [('v', 'v'), ('v', 'w'), ('w', 'w')]:
        d = ('C', x, i2, i3, ('mix', one(i2, m2), one(i3, m3)))
        d = ('mix', d, ('ax', FRESH(), FRESH(), F))   # repeated formula at another address
        states = [d]
        es = e_normalise(d)
        states += es[1:]
        top = es[-1]
        c_node = top[1]
        out = norm_ctr(c_node, states, lambda t: ('mix', t, top[2]))
        assert no_disj_ctr(out)
        n += check_states(states, ('nested', m2, m3))
    return n


def run_identities():
    """Both E shapes with negative literals, nested, in a nonempty context."""
    n = 0
    for A in [('and', w.lit('a', False), w.lit('b')),
              ('or', w.lit('a'), w.lit('b', False)),
              ('and', ('or', w.lit('a', False), w.lit('c')), w.lit('b', False)),
              ('or', ('and', w.lit('a'), w.lit('d', False)), ('or', w.lit('c', False), w.lit('a')))]:
        p, q = FRESH(), FRESH()
        d = ('mix', ('ax', p, q, A), ('ax', FRESH(), FRESH(), A))
        states = e_normalise(d)
        assert all(x[0] != 'ax' or x[3][0] == 'lit' for _, x in w.positions(states[-1]))
        n += check_states(states, ('E', A))
    return n


def run_marked_identity():
    """M4 on a compound identity: marking either port kills every wire."""
    n = 0
    for A in [('and', w.lit('a', False), w.lit('b')), ('or', w.lit('a'), ('and', w.lit('b'), w.lit('c', False)))]:
        for port in (0, 1):
            p, q = FRESH(), FRESH()
            ax = ('ax', p, q, A)
            marked = ('mark', (p, q)[port], ax)
            pad = ('W', p, A, ('W', q, w.neg(A), ('star',)))
            def ctx(t):
                return ('mix', t, ('ax', 'ctx0', 'ctx1', w.lit('d')))
            for s, t in [(marked, pad)]:
                c1, c2 = ctx(s), ctx(t)
                assert w.conclusion(c1) == w.conclusion(c2)
                assert w.cp_iso(c1, c2), (A, port)
                assert not w.hub(marked)[1], (A, port)   # no surviving token
                # also after one E layer under the mark
                expanded = ('mark', (p, q)[port], w.eta_step(ax, FRESH))
                assert w.cp_iso(ctx(expanded), c2), (A, port, 'E under mark')
                n += 3
    return n


if __name__ == '__main__':
    a = run_contractions()
    b = run_nested()
    c = run_identities()
    d = run_marked_identity()
    print(f'contraction redexes (9 ordered pairs and weakened copies, conjunction and Mix): {a} states')
    print(f'nested disjunction contractions: {b} states')
    print(f'compound identities (both E shapes, negative literals): {c} states')
    print(f'marked compound identities (M4, both ports): {d} comparisons')
    print('all G5e occurrence-model checks passed')
