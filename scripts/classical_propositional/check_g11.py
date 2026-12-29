"""Bounded checks for G11. See docs/classical/propositional/finite-families.md. Run without -O.

  truth    paths between `long n` and `short n`, with and without contraction on ⊤
  scheme   for one small instance of every scheme of the three families, a path that uses only
           the other schemes and the fixed moves, or the bound that was reached

The terms are those of lk_weak.py. Occurrences have names, so address transport is not checked.
⊤ is the literal TOP, and a truth axiom is an axiom whose second end is a ghost. Ghosts are
not in the conclusion and no rule uses them. Every edge of a path is checked: both sides are
well-formed, they have one conclusion and isomorphic drawings.

Nothing is random. A search that ends at a bound proves nothing. The answers are the Lean theorems.
"""
from collections import Counter, deque
from concurrent.futures import ProcessPoolExecutor
from itertools import count, permutations, product

if __package__:
    from . import lk_weak as w
    from .check_g9 import raw_swap, sources
else:
    import lk_weak as w
    from check_g9 import raw_swap, sources

GROW = 4        # rules by which a proof may exceed the larger end of a path
STATES = 3000   # proofs that are kept on each side of one search
STEPS = 900     # proofs whose neighbours are computed in one search
TRUTH = 3       # n in `long n`
NARROW = 1500   # proofs kept on each side when ⊤ cannot be contracted
TOP, BOT = w.lit('⊤'), w.lit('⊤', False)


# Terms with truth axioms.

def ghost(x):
    return isinstance(x, tuple) and x[0] == 'ghost'


def one(x, k=0):
    return 'ax', x, ('ghost', k), TOP


def is_one(d):
    return d[0] == 'ax' and ghost(d[2])


def named(d, tick=None):
    """Different names for all ghosts."""
    tick = tick or count()
    if is_one(d):
        return one(d[1], next(tick))
    for i in w.CHILD[d[0]]:
        d = w.set_child(d, i, named(d[i], tick))
    return d


def clean(d):
    """No rule uses a ghost."""
    own = {'ax': (1,), 'W': (1,), 'or2': (1, 2, 3), 'or0': (1, 2), 'or1': (1, 3),
           'C': (1, 2, 3), 'and': (1, 2, 4), 'mark': (1,)}.get(d[0], ())
    return not any(ghost(d[i]) for i in own) and all(map(clean, w.children(d)))


def ends(d):
    return {x: f for x, f in w.conclusion(d).items() if not ghost(x)}


def contractible(f, wide, raw):
    return raw or (f[0] != 'or' and (wide or f not in (TOP, BOT)))


def legal(d, wide, raw):
    """Well-formed, with contraction only where the calculus has it."""
    try:
        c = w.conclusion(d)
    except (ValueError, KeyError):
        return False
    return clean(d) and all(contractible(w.conclusion(x)[x[1]], wide, raw)
                            for _, x in w.positions(d) if x[0] == 'C') and c is not None


def expanded(d):
    """The expansion of the identities on ⊤ and ⊥."""
    if d[0] == 'ax' and d[3] in (TOP, BOT) and not ghost(d[2]):
        x, y = (d[1], d[2]) if d[3] == TOP else (d[2], d[1])
        return 'W', y, BOT, one(x)
    if d[0] == 'ax' and d[3][0] != 'lit':
        return expanded(w.eta(d[3], d[1], d[2]))
    for i in w.CHILD[d[0]]:
        d = w.set_child(d, i, expanded(d[i]))
    return d


def drawing(d):
    c, t, e = w.hub(named(expanded(d)))
    return ({x: f for x, f in c.items() if not ghost(x)},
            {k: ('⊤', ()) if ghost(x) else (x, p) for k, (x, p) in t.items()}, e)


def sound(p, q):
    return ends(p) == ends(q) and w.iso(drawing(p), drawing(q))


def truths(d):
    return sum(is_one(x) for _, x in w.positions(d))


def mixes(d):
    return sum(x[0] == 'mix' for _, x in w.positions(d))


# The schemes. Lower-case names are occurrences, upper-case names are formulas, H is a hole.
# A name with a digit is an input of the occurrence without it.

def H(i, **names):
    return ('H', i, tuple(names.items()))


def W(x, f, p):
    return 'W', x, f, p


def M(x, p):
    return 'mark', x, p


def conj(x, p, q):
    return 'and', x, x+'0', p, x+'1', q


def dead(x, p, q, a='A', b='B'):
    return conj(x, W(x+'0', a, p), W(x+'1', b, q))


def mix(p, q):
    return 'mix', p, q


def un(r, x, p):
    return {'or2': ('or2', x, x+'0', x+'1', p), 'or0': ('or0', x, x+'0', 'B', p),
            'or1': ('or1', x, 'A', x+'1', p), 'ctr': ('C', x, x+'2', x+'3', p)}[r]


def ins(r, x):
    return {'or2': '01', 'or0': '0', 'or1': '1', 'ctr': '23'}[r]


def ax(x, y, n):
    return 'ax', x, y, ('lit', n, False)


def dax(x, y, n):
    return M(x, ax(x, y, n))


def T(x):
    return 'ax', x, 'ghost', TOP


def pads(x, y, n, p):
    return W(x, ('lit', n, False), W(y, ('lit', n, True), p))


AB = ('and', 'A', 'B')
STAR = ('star',)
RULES = 'or0', 'or1', 'or2', 'ctr'


def linear_schemes():
    s = {'exchange': (W('x', AB, dead('y', H(0), H(1), 'C', 'D')),
                      W('y', ('and', 'C', 'D'), dead('x', H(0), H(1)))),
         'swap': (dead('x', H(0), H(1)), dead('x', H(1), H(0))),
         'drop': (dead('x', dax('a', 'b', 'n'), H(0)), W('x', AB, pads('a', 'b', 'n', H(0)))),
         'o2a': (un('ctr', 'x', W('x2', 'A', H(0))), H(0, x3='x')),
         'o2b': (un('ctr', 'x', W('x3', 'A', H(0))), H(0, x2='x')),
         'ww': (W('y', 'B', W('x', 'A', H(0))), W('x', 'A', W('y', 'B', H(0)))),
         'wmixL': (mix(W('x', 'A', H(0)), H(1)), W('x', 'A', mix(H(0), H(1)))),
         'wmixR': (mix(H(0), W('x', 'A', H(1))), W('x', 'A', mix(H(0), H(1)))),
         'wandL': (conj('x', W('y', 'A', H(0)), H(1)), W('y', 'A', conj('x', H(0), H(1)))),
         'wandR': (conj('x', H(0), W('y', 'A', H(1))), W('y', 'A', conj('x', H(0), H(1)))),
         'o4': (dead('x', H(0), H(1)), W('x', AB, mix(H(0), H(1)))),
         'o3a': (un('or2', 'x', W('x0', 'A', H(0))), un('or1', 'x', H(0))),
         'o3b': (un('or2', 'x', W('x1', 'B', H(0))), un('or0', 'x', H(0))),
         'o3c': (un('or0', 'x', W('x0', 'A', H(0))), W('x', ('or', 'A', 'B'), H(0))),
         'o3d': (un('or1', 'x', W('x1', 'B', H(0))), W('x', ('or', 'A', 'B'), H(0))),
         'm2wk': (M('y', W('x', 'A', H(0))), W('x', 'A', M('y', H(0)))),
         'm2and': (M('x', conj('x', H(0), H(1))), conj('x', M('x0', H(0)), M('x1', H(1)))),
         'm2mixL': (M('y', mix(H(0), H(1))), mix(M('y', H(0)), H(1))),
         'm2mixR': (M('y', mix(H(0), H(1))), mix(H(0), M('y', H(1)))),
         'm2andL': (M('y', conj('x', H(0), H(1))), conj('x', M('y', H(0)), H(1))),
         'm2andR': (M('y', conj('x', H(0), H(1))), conj('x', H(0), M('y', H(1)))),
         'm2comm': (M('y', M('x', H(0))), M('x', M('y', H(0)))),
         'm2idem': (M('x', M('x', H(0))), M('x', H(0))),
         'm3': (M('x', W('x', 'A', H(0))), W('x', 'A', H(0))),
         'm1R': (conj('x', W('x0', 'A', H(0)), H(1)), conj('x', W('x0', 'A', H(0)), M('x1', H(1)))),
         'm1L': (conj('x', H(0), W('x1', 'A', H(1))), conj('x', M('x0', H(0)), W('x1', 'A', H(1)))),
         'flip': (M('y', ax('x', 'y', 'n')), dax('x', 'y', 'n')),
         'exch': (pads('x', 'y', 'n', dax('a', 'b', 'm')), pads('a', 'b', 'm', dax('x', 'y', 'n'))),
         'absorb': (mix(dax('x', 'y', 'n'), H(0)), pads('x', 'y', 'n', H(0))),
         'm6R': (conj('x', M('x0', H(0)), H(1)), conj('x', M('x0', H(0)), M('x1', H(1)))),
         'm6L': (conj('x', H(0), M('x1', H(1))), conj('x', M('x0', H(0)), M('x1', H(1))))}
    for r in RULES:
        s['wun_'+r] = un(r, 'x', W('y', 'C', H(0))), W('y', 'C', un(r, 'x', H(0)))
        p = H(0)
        for i in reversed(ins(r, 'x')):
            p = M('x'+i, p)
        s['m2un_'+r] = M('x', un(r, 'x', H(0))), un(r, 'x', p)
        s['m2side_'+r] = M('y', un(r, 'x', H(0))), un(r, 'x', M('y', H(0)))
    return s


MIXLESS = linear_schemes()
NEEDED = {'o3a', 'o3b', 'm2un_or2', 'm2un_ctr', 'm2and', 'flip', 'drop', 'ww', 'wandL', 'wandR',
          'wun_or2', 'wun_ctr', 'm2side_or2', 'm2side_ctr', 'm2wk', 'm2andL', 'm2andR'}
TOPS = MIXLESS | {
    'dropT': (dead('x', M('a', T('a')), H(0)), W('x', AB, W('a', TOP, H(0)))),
    'exchT': (W('a', TOP, dax('x', 'y', 'n')), pads('x', 'y', 'n', M('a', T('a')))),
    'exchTT': (W('a', TOP, M('b', T('b'))), W('b', TOP, M('a', T('a')))),
    'absorbT': (mix(M('x', T('x')), H(0)), W('x', TOP, H(0)))}


def side(s, x, p, q):
    """The premise with the dead occurrence is on the left if s holds."""
    return conj(x, p, q) if s else conj(x, q, p)


def killed(s, a, b):
    return ('and', a, b) if s else ('and', b, a)


def raw_schemes():
    out = {'unitL': (mix(STAR, H(0)), H(0)), 'unitR': (mix(H(0), STAR), H(0))}
    for s, name in ((True, 'T'), (False, 'F')):
        d, l = '01' if s else '10'
        swap = ('S', 2, 'x2'+l, 'x3'+l)
        out['exch'+name] = tuple(
            ('C', 'x', 'x2', 'x3', side(s, 'x2', W('x2'+d, 'A', H(0)),
                                       side(s, 'x3', W('x3'+d, 'A', H(1)), h)))
            for h in (H(2), swap))
        start = W('x'+d, 'A', STAR)
        for b in (True, False):
            out[f'del{name} {b}'.lower()] = (side(s, 'x', start, ('E', 0, 'x'+l, 'y', b)),
                                             W('x', killed(s, 'A', 'B'), W('y', ('lit', 'n', b), STAR)))
        out['one'+name] = side(s, 'x', start, ('E', 0, 'x'+l)), W('x', killed(s, 'A', 'B'), STAR)
        out['wipe'+name] = (side(s, 'x', start, W('x'+l, 'B', H(0))), W('x', killed(s, 'A', 'B'), H(0)))
    return out


UNITS = raw_schemes()
RAW = {n: s for n, s in UNITS.items() if not n.startswith('one')}


# Matching and replacement.

def match(p, d, env):
    """All ways to match the pattern p with the term, formula or name d."""
    if isinstance(p, str):
        if p == 'ghost':
            ok = ghost(d)
        elif p in ('n', 'm'):
            ok = isinstance(d, str) and d != '⊤' and env.get(p, d) == d
        elif p[0].isupper():
            ok = isinstance(d, tuple) and env.get(p, d) == d
        elif p == '⊤':
            ok = d == p
        else:
            ok = not ghost(d) and env.get(p, d) == d and all(
                v != d for k, v in env.items() if k != p and k[0].islower() and k not in ('n', 'm'))
        if ok:
            yield {**env, p: d} if p != 'ghost' else env
        return
    if not isinstance(p, tuple):
        if p == d:
            yield env
        return
    if p[0] == 'H':
        yield {**env, ('H', p[1]): d}
        return
    if p[0] == 'E':
        # The conclusion of the hole is exactly the listed occurrences.
        c = ends(d)
        left = c.keys() - {env.get(p[2])}
        if env.get(p[2]) not in c or len(left) != len(p)-3-(len(p) > 3):
            return
        env = {**env, ('H', p[1]): d, 'B': c[env[p[2]]]}
        if len(p) == 3:
            yield env
        elif c[y := left.pop()][0] == 'lit' and c[y][1] != '⊤' and c[y][2] == p[4]:
            yield {**env, p[3]: y, 'n': c[y][1]}
        return
    if not isinstance(d, tuple) or len(p) != len(d) or p[0] != d[0]:
        return
    todo = [env]
    for a, b in zip(p[1:], d[1:]):
        todo = [e for old in todo for e in match(a, b, old)]
    yield from todo


def fill(p, env, fresh):
    """All values of a pattern. Names without a value are new."""
    if isinstance(p, str):
        if p not in env:
            if p[0].isupper():
                return []
            env[p] = fresh()
        return [env[p]] if p != '⊤' else [p]
    if not isinstance(p, tuple):
        return [p]
    if p[0] in ('H', 'S', 'E'):
        d = env.get(('H', p[1]))
        if d is None:
            return []
        if p[0] == 'H':
            return [w.rename(d, {env[a]: env[b] for a, b in p[2]})]
        a, b = (sources(d, env[z]) for z in p[2:4])
        return [raw_swap(d, x, y) for x, f in a.items() for y, g in b.items() if f == g]
    out = [(p[0],)]
    for a in p[1:]:
        if a == 'ghost':
            out = [t+(('ghost', fresh()),) for t in out]
        else:
            out = [t+(v,) for t in out for v in fill(a, env, fresh)]
    return out


def applications(d, scheme, fresh, wide, raw):
    """One scheme at the root of d, in both directions."""
    l, r = scheme
    for p, q in ((l, r), (r, l)):
        if p[0] == 'H' and p[2]:
            # A contraction with a weakened copy is created.
            (new, x), = p[2]
            for o, f in ends(d).items():
                if contractible(f, wide, raw):
                    n = fresh()
                    env = {x: o, new: n, 'A': f, ('H', 0): w.rename(d, {o: n})}
                    yield from fill(q, env, fresh)
        elif 'S' not in [x[0] for x in parts(p)]:
            for env in match(p, d, {}):
                yield from fill(q, env, fresh)


def parts(p):
    if isinstance(p, tuple) and p:
        yield p
        for q in p[1:]:
            yield from parts(q)


def rotations(d):
    """The 24 permutations of G5 in both directions."""
    k, out = d[0], []
    unary = 'or0', 'or1', 'or2', 'C'
    if k in unary:
        t = d[4]
        if t[0] in unary and t[1] not in w.inputs(d):
            yield t[:4]+(d[:4]+(t[4],),)
        if t[0] in ('and', 'mix') and (t[0] == 'mix' or t[1] not in w.inputs(d)):
            for i in w.CHILD[t[0]]:
                if set(w.inputs(d)) <= ends(t[i]).keys() - set(w.inputs(t)):
                    yield w.set_child(t, i, d[:4]+(t[i],))
    if k == 'C':
        yield 'C', d[1], d[3], d[2], d[4]
        t = d[4]
        if t[0] == 'C' and t[1] == d[2]:
            yield 'C', d[1], t[2], t[1], ('C', t[1], t[3], d[3], t[4])
        if t[0] == 'C' and t[1] == d[3]:
            yield 'C', d[1], t[1], t[3], ('C', t[1], d[2], t[2], t[4])
    if k in ('and', 'mix'):
        for i in w.CHILD[k]:
            t = d[i]
            if t[0] in unary and t[1] not in w.inputs(d):
                yield t[:4]+(w.set_child(d, i, t[4]),)
            if t[0] == 'and' and (k == 'mix' or t[1] not in w.inputs(d)):
                for j in (3, 5):
                    if k == 'mix' or d[i-1] in ends(t[j]):
                        yield w.set_child(t, j, w.set_child(d, i, t[j]))
            if k == 'and' and t[0] == 'mix':
                for j in (1, 2):
                    if d[i-1] in ends(t[j]):
                        inner = w.set_child(d, i, t[j])
                        yield ('mix', inner, t[2]) if j == 1 else ('mix', t[1], inner)
    if k == 'mix':
        yield 'mix', d[2], d[1]
        if d[1][0] == 'mix':
            yield 'mix', d[1][1], ('mix', d[1][2], d[2])
        if d[2][0] == 'mix':
            yield 'mix', ('mix', d[1], d[2][1]), d[2][2]


def fixed(d, units, fresh):
    """The moves that every raw family may use, besides the rotations."""
    if d[0] == 'ax' and not ghost(d[2]):
        if d[3][0] != 'lit':
            yield w.eta_step(d, fresh)
        elif d[3] in (TOP, BOT):
            yield expanded(d)
    if d[0] == 'C' and d[4][0] == 'or2' and d[4][4][0] == 'or2' and {d[4][1], d[4][4][1]} == {d[2], d[3]}:
        yield w.d_move(d, fresh)
    rules = ('O1', 'O2', 'O3') + (() if units else ('O5',))
    for _, new in w.local_moves(d, rules+('O4',), fresh):
        yield new


def neighbours(d, schemes, mode, fresh):
    """All proofs one step away, with the name of the step."""
    wide, raw, units, mf = mode
    for path, x in w.positions(d):
        steps = [('rotation', y) for y in rotations(x)]
        steps += [(n, y) for n, s in schemes.items() for y in applications(x, s, fresh, wide, raw)]
        if raw:
            steps += [('fixed', y) for y in fixed(x, units, fresh)]
        for name, y in steps:
            if mf and mixes(y) > 0:
                continue
            if legal(y, wide, raw) and ends(y) == ends(x):
                new = w.replace(d, path, y)
                if legal(new, wide, raw):
                    yield name, new


def key(d, keep):
    """Names by order of appearance, for the ghosts separately."""
    d = named(d)
    return w.canon(d, keep | set(filter(ghost, w.ids(d))))


def search(p, q, schemes, mode, states=STATES, grow=GROW, tick=None):
    """Breadth first from both ends. Return the path, if there is one, and a log."""
    fresh = tick or w.Fresh('k')
    keep = set(ends(p))
    cap = max(w.nodes(p), w.nodes(q))+grow
    p, q = key(p, keep), key(q, keep)
    seen = {p: (None, None)}, {q: (None, None)}
    queue = deque([p]), deque([q])
    log = Counter(size=cap, width=len(keep))

    def trace(k):
        left, right = [(k, None)], []
        a = k
        while seen[0][a][0] is not None:
            n, a = seen[0][a][1], seen[0][a][0]
            left.append((a, n))
        a = k
        while seen[1][a][0] is not None:
            n, a = seen[1][a][1], seen[1][a][0]
            right.append((n, a))
        out, names = [left[-1][0]], []
        for i in range(len(left)-1, 0, -1):
            names.append(left[i][1])
            out.append(left[i-1][0])
        for n, a in right:
            names.append(n)
            out.append(a)
        return out, names

    if p == q:
        return trace(p), log
    while queue[0] or queue[1]:
        i = 0 if queue[0] and (not queue[1] or len(seen[0]) <= len(seen[1])) else 1
        d = queue[i].popleft()
        log['expanded'] += 1
        for name, y in neighbours(d, schemes, mode, fresh):
            if w.nodes(y) > cap:
                log['too large'] += 1
                continue
            k = key(y, keep)
            if k in seen[i]:
                continue
            seen[i][k] = d, name
            if k in seen[1-i]:
                log['states'] = len(seen[0])+len(seen[1])
                return trace(k), log
            queue[i].append(k)
        if min(len(seen[0]), len(seen[1])) >= states or max(map(len, seen)) >= 2*states \
                or log['expanded'] >= STEPS:
            log['frontier'] = len(queue[0])+len(queue[1])
            break
    log['states'] = len(seen[0])+len(seen[1])
    log['seen'] = seen
    return None, log


def verify(path, mode):
    wide, raw, _, mf = mode
    for p, q in zip(path, path[1:]):
        assert legal(q, wide, raw) and sound(p, q), (p, q)
    assert not mf or not any(map(mixes, path))


# Small instances.

def fillers(raw, units):
    p, q = w.lit('p'), w.lit('q')
    out = [('ax', 0, 1, w.neg(p)), ('ax', 0, 1, w.neg(q))]
    if raw:
        out.append(STAR)
    if units:
        out.append(one(0))
    out += [('W', 2, f, ('ax', 0, 1, w.neg(g))) for g in (p, q) for f in (p, w.neg(p), q)]
    out += [('W', 2, ('and', p, q), out[0]), ('mark', 1, out[0]),
            ('and', 2, 0, ('ax', 0, 1, p), 3, ('ax', 3, 4, q)),
            ('W', 3, p, ('W', 2, q, ('ax', 0, 1, w.neg(p))))]
    return out


def holes(p):
    return sorted({x[1] for x in parts(p) if x[0] in ('H', 'S', 'E')})


def names(p):
    if isinstance(p, str):
        return {p} if p[0].islower() and p not in ('n', 'm', 'ghost') else set()
    if isinstance(p, tuple):
        return set().union(*map(names, p[1:])) if len(p) > 1 else set()
    return set()


def instance(scheme, mode):
    """The first small instance, with proofs that have no mark in the holes if possible."""
    wide, raw, units, mf = mode
    l, r = scheme
    hs, vs, tick = holes(l), sorted(names(l) | names(r)), w.Fresh('z')
    pool = []
    for d in fillers(raw, units):
        own = sorted(ends(d))
        for v in product(vs+[None], repeat=len(own)):
            got = [x for x in v if x]
            if len(got) == len(set(got)):
                pool.append((d, own, v))
    pool.sort(key=lambda t: (w.nodes(t[0]), -sum(x is None for x in t[2])))
    base = {'A': w.lit('p'), 'B': w.lit('q'), 'C': w.lit('r'), 'D': w.lit('s'), 'n': 'p', 'm': 'q'}
    base |= {v: v for v in vs}
    tests = sorted(product(range(len(pool)), repeat=len(hs)), key=sum) if len(hs) < 3 else (
        (i, i, k) for i in range(12) for k in range(len(pool)))
    for test in tests:
        env = dict(base)
        for h, i in zip(hs, test):
            d, own, v = pool[i]
            env['H', h] = w.rename(d, {o: x or tick() for o, x in zip(own, v)})
        try:
            if any(x[0] == 'E' for x in parts(l)):
                e = next(x for x in parts(l) if x[0] == 'E')
                if ends(env['H', 0]).keys() != {x for x in e[2:4] if isinstance(x, str)}:
                    continue
                env['B'] = ends(env['H', 0])[e[2]]
                if len(e) > 3:
                    f = ends(env['H', 0])[e[3]]
                    if f[0] != 'lit' or f[2] != e[4]:
                        continue
                    env['n'] = f[1]
                left = [t for t in fill_exact(l, env, tick)]
            else:
                left = fill(l, env, tick)
            for p, q in product(left, fill(r, env, tick)):
                if p != q and legal(p, wide, raw) and legal(q, wide, raw) and ends(p) == ends(q):
                    p, q = named(p), named(q)
                    if mf and mixes(p)+mixes(q):
                        return None
                    if sound(p, q):
                        return p, q
        except (ValueError, KeyError):
            continue
    return None


def fill_exact(p, env, tick):
    def plain(x):
        if isinstance(x, tuple) and x:
            return ('H', x[1], ()) if x[0] == 'E' else tuple(map(plain, x))
        return x
    return fill(plain(p), env, tick)


FAMILIES = {'mixless': (MIXLESS, False, False), 'mixlessRaw': (RAW, True, False),
            'rawFamily with units': (UNITS, True, True)}


def scheme_case(family, name, mf):
    schemes, raw, units = FAMILIES[family]
    mode = True, raw, units, mf
    stats = Counter()
    tag = family, 'Mix-free' if mf else 'with Mix', name
    got = instance(schemes[name], mode)
    if got is None:
        assert mf and any(x[0] == 'mix' for s in schemes[name] for x in parts(s)), tag
        return {(*tag, 'contains a Mix, no instance'): 1}
    p, q = got
    # The scheme itself joins the two sides, so the instance is one of the step relation.
    fresh = w.Fresh('i')
    keep = set(ends(p))
    assert any(key(y, keep) == key(q, keep) for a, b in ((p, q),)
               for y in applications(a, schemes[name], fresh, True, raw)), tag
    rest = {n: s for n, s in schemes.items() if n != name}
    path, log = search(p, q, rest, mode)
    if path is None:
        what = 'no path, the search is complete' if not log['frontier'] and not log['too large'] else \
            'no path within the bounds'
        stats[(*tag, what, f"size {log['size']}, width {log['width']}, {log['states']} proofs, "
               f"{log['frontier']} not expanded, {log['too large']} too large")] = 1
    else:
        verify(path[0], mode)
        assert name not in path[1]
        stats[(*tag, 'path', f'{len(path[1])} steps')] = 1
    return stats


# The pairs of proofs by which Lean shows that a scheme is needed, where the smallest instance has a path.

def lit(n, pos=False):
    return w.lit(f'v{n}', pos)


def link(x, y, n):
    return 'ax', x, y, lit(n)


def beside(t):
    """`side` in Lean: a conjunction whose left premise weakens its input."""
    return 'and', '0', '00', ('W', '00', lit(5), link('1', '2', 0)), '10', t


def separated(name):
    """Two isomorphic proofs. No path through the other schemes joins them, by the theorem
    `wun_ctr_needed`, `m2un_ctr_needed`, `m2side_or2_needed`, `m2side_ctr_needed` or `raw_del_needed`."""
    if name == 'wun_ctr':
        # Both copies end links, so no rotation of a weakened copy helps.
        core = 'and', '4', '04', link('25', '04', 1), '14', link('35', '14', 1)
        return (('C', '5', '25', '35', ('W', '6', lit(5), core)),
                ('W', '6', lit(5), ('C', '5', '25', '35', core)))
    if name == 'm2un_ctr':
        t = 'and', '3', '03', link('03', '210', 1), '13', link('13', '310', 1)
        return (beside(('C', '10', '210', '310', t)),
                ('W', '0', ('and', lit(5), lit(1, True)),
                 ('W', '3', ('and', lit(1), lit(1)), link('1', '2', 0))))
    if name in ('m2side_or2', 'm2side_ctr'):
        rule, a, b = ('or2', '0', '1') if name == 'm2side_or2' else ('C', '2', '3')
        def half(i, n, m):
            x, y = i+'3', i+'10'
            return rule, x, a+x, b+x, ('and', y, '0'+y, link('0'+y, a+x, n), '1'+y, link('1'+y, b+x, m))
        other = (1, 2, 3, 4) if rule == 'or2' else (1, 1, 3, 3)
        t = 'or2', '10', '010', '110', ('and', '3', '03', half('0', *other[:2]), '13', half('1', *other[2:]))
        def dual(n, m):
            return ('or', lit(n, True), lit(m, True)) if rule == 'or2' else lit(n, True)
        n, m, k, l = other
        dead = 'and', lit(5), ('or', ('and', lit(n), lit(m)), ('and', lit(k), lit(l)))
        return (beside(t), ('W', '0', dead,
                            ('W', '3', ('and', dual(n, m), dual(k, l)), link('1', '2', 0))))
    dead = 'W', 'l', lit(0, True), link('3', '4', 3)
    live = 'or0', 'r', '010', lit(2, True), link('010', '1', 1)
    parts_ = lit(0, True), ('or', lit(1), lit(2, True))
    if name == 'delf true':
        dead, live, parts_ = ('or0', 'l', '010', lit(2, True), link('010', '1', 1)), (
            'W', 'r', lit(0, True), link('3', '4', 3)), parts_[::-1]
    return (('and', '0', 'l', dead, 'r', live),
            ('W', '0', ('and', *parts_), ('W', '1', lit(1, True), link('3', '4', 3))))


def separated_case(family, name, mf):
    schemes, raw, units = FAMILIES[family]
    mode = True, raw, units, mf
    p, q = map(named, separated(name))
    assert legal(p, True, raw) and legal(q, True, raw) and ends(p) == ends(q) and sound(p, q)
    assert mixes(p) == mixes(q) == 0
    path, log = search(p, q, {n: s for n, s in schemes.items() if n != name}, mode)
    assert path is None, (name, path)
    return {(family, 'Mix-free' if mf else 'with Mix', name, 'the pair of the Lean theorem',
             'no path within the bounds', f"size {log['size']}, width {log['width']}, "
             f"{log['states']} proofs, {log['frontier']} not expanded, {log['too large']} too large"): 1}


# Truth axioms.

def tower(n):
    return TOP if n == 0 else ('and', TOP, tower(n-1))


def full(x, n):
    return one(x) if n == 0 else ('and', x, x+'0', one(x+'0'), x+'1', full(x+'1', n-1))


P = w.lit('p', False)


def long(n):
    return named(('and', 'x', 'x0', ('W', 'x0', P, one('y')), 'x1', full('x1', n)))


def short(n):
    return 'W', 'x', ('and', P, tower(n)), one('y')


def truth_path(n):
    """Proofs on the way from `long n` to `short n`. The gaps are closed by searches."""
    def around(t):
        return 'and', 'x', 'x0', ('W', 'x0', P, one('y')), 'x1', t

    def nest(k, inner):
        """The first k conjunctions of the dead branch, with every axiom marked."""
        def go(x, i):
            if i == k:
                return inner(x)
            return 'and', x, x+'0', M(x+'0', one(x+'0')), x+'1', go(x+'1', i+1)
        return go('x1', 0)

    def copy(t, y='y', z='z'):
        """t(y') below a contraction of y with a weakened copy z."""
        return 'C', 'y', z, 'y3', ('W', z, TOP, t)

    out = [long(n), around(M('x1', full('x1', n)))]
    for k in range(1, n+1):
        out.append(around(nest(k, lambda x: M(x, full(x, n-k)))))
    out[-1] = around(nest(n, lambda x: M(x, one(x))))
    # A dead truth axiom moves to y, through a new copy of ⊤.
    here = 'and', 'x', 'x0', ('W', 'x0', P, one('y3')), 'x1'
    low = lambda x: M(x, one(x))
    out.append(copy((*here, nest(n, low))))
    out.append(('C', 'y', 'z', 'y3', (*here, nest(n, lambda x: ('W', 'z', TOP, low(x))))))
    out.append(('C', 'y', 'z', 'y3', (*here, nest(n, lambda x: ('W', x, TOP, M('z', one('z')))))))
    for k in range(n-1, -1, -1):
        def body(top):
            return lambda x: ('and', x, x+'0', top(x+'0'), x+'1',
                              ('W', x+'1', tower(n-k-1), M('z', one('z'))))
        three = lambda t: ('C', 'y', 'v', 'y3', ('C', 'v', 'u', 'z', t))
        out.append(('C', 'y', 'z', 'y3', (*here, nest(k, body(low)))))
        out.append(three(('W', 'u', TOP, (*here, nest(k, body(low))))))
        out.append(three((*here, nest(k, body(lambda a: ('W', 'u', TOP, low(a)))))))
        out.append(three((*here, nest(k, body(lambda a: ('W', a, TOP, M('u', one('u'))))))))
        out.append(three((*here, nest(k, lambda x: (
            'W', x, tower(n-k), ('W', 'u', TOP, M('z', one('z'))))))))
        out.append(three(('W', 'u', TOP, (*here, nest(k, lambda x: (
            'W', x, tower(n-k), M('z', one('z'))))))))
        out.append(('C', 'y', 'z', 'y3', (*here, nest(k, lambda x: (
            'W', x, tower(n-k), M('z', one('z')))))))
    out.append(('C', 'y', 'z', 'y3', ('and', 'x', 'x0', ('W', 'x0', P, M('z', one('z'))), 'x1',
                                      ('W', 'x1', tower(n), one('y3')))))
    out.append(('C', 'y', 'z', 'y3', ('W', 'x', ('and', P, tower(n)), ('W', 'z', TOP, one('y3')))))
    out.append(short(n))
    return [named(d) for d in out]


CREATE = 'o2a', 'o2b', 'o3a', 'o3b', 'o3c', 'o3d', 'm2idem', 'm3'


def truth(n):
    stats = Counter()
    mode = True, False, False, True
    for a, b in zip(points := truth_path(n), points[1:]):
        assert legal(b, True, False) and sound(a, b), (n, a, b)
    path, used = [key(points[0], {'x', 'y'})], []
    for a, b in zip(points, points[1:]):
        # Most gaps only move weakenings and marks.
        got, log = search(a, b, {k: v for k, v in TOPS.items() if k not in CREATE}, mode)
        if got is None:
            got, log = search(a, b, TOPS, mode)
        assert got is not None, (n, a, b, dict(log, seen=None))
        path += got[0][1:]
        used += got[1]
    verify(path, mode)
    counts = [truths(d) for d in path]
    assert counts[0] == n+2 and counts[-1] == 1
    assert all(abs(a-b) <= 1 for a, b in zip(counts, counts[1:]))
    stats['long and short', n, '⊤ contracted', f'path of {len(used)} steps', 'truth axioms '+
          ' '.join(str(c) for i, c in enumerate(counts) if i == 0 or c != counts[i-1])] = 1
    stats['long and short', n, '⊤ contracted', f'largest proof {max(map(w.nodes, path))}, no Mix'] = 1
    for mf in (True, False):
        # `gap`: one truth axiom, or at least n+2.
        schemes = MIXLESS | {k: TOPS[k] for k in ('dropT', 'exchT', 'exchTT', 'absorbT')}
        got, log = search(long(n), short(n), schemes, (False, False, False, mf), states=NARROW)
        assert got is None
        seen = Counter(truths(d) for s in log['seen'] for d in s)
        assert all(c == 1 or c >= n+2 for c in seen), seen
        stats['long and short', n, '⊤ not contracted', 'Mix-free' if mf else 'with Mix',
              'no path within the bounds', f"size {log['size']}, {log['states']} proofs, "
              f"{log['frontier']} not expanded, {log['too large']} too large",
              'truth axioms '+' '.join(map(str, sorted(seen)))] = 1
    return stats


JOBS = [(truth, n) for n in range(1, TRUTH+1)] + [
    (scheme_case, f, n, mf) for f, (s, raw, _) in FAMILIES.items() for n in s
    for mf in ((True, False) if raw else (True,))] + [
    (separated_case, 'mixless', n, True) for n in ('wun_ctr', 'm2un_ctr', 'm2side_or2', 'm2side_ctr')] + [
    (separated_case, 'mixlessRaw', n, mf) for n in ('delt true', 'delf true') for mf in (True, False)]


def job(k):
    f, *args = JOBS[k]
    return f(*args)


def suite(workers=4):
    if not __debug__:
        raise RuntimeError('Run without -O so the checks are enabled')
    out = Counter()
    with ProcessPoolExecutor(workers) as run:
        for stats in run.map(job, range(len(JOBS))):
            out.update(stats)
    return out


if __name__ == '__main__':
    import sys
    sys.stdout.reconfigure(encoding='utf-8')
    print('No random choices')
    print('Bounds', dict(growth=GROW, states=STATES, steps=STEPS, truth=TRUTH, narrow=NARROW))
    for k in suite():
        print(', '.join(map(str, k)))
    print('Not explored: the proofs counted above as not expanded or too large, larger instances,')
    print('and the steps that create a deleted conjunct (`del`, `one`) or a distribution D backwards.')
