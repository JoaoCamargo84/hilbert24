"""Test the independent root probes and universal pullback on small cuts.
Use direct G8b answers only as a reference for the image of the probe.
A name is shared across roots precisely when the endpoints form a pair.
"""
import _paths
from collections import Counter
import random
import check_g12 as g, check_g8k as k, check_g8h as c
from g12_probes import inspect_cut


def pressures(cut, st, first=False):
    r = inspect_cut(cut, first=first)
    st['inputs'] += 1
    st['words'] += len(r.weights)
    st['largest rectangle family'] = max(st['largest rectangle family'], r.targets)
    st[r.agreement, r.contact] += 1
    st['not once'] += not k.single(*cut)


def main():
    st=Counter()
    for cut in k.small_cuts(): pressures(cut,st,True)
    print('sample',st,flush=True)
    st=Counter()
    for n,cut,_ in c.examples():
        if n in ['identity','context','twice']: pressures(cut,st,True)
    print('named',st,flush=True)
    st=Counter()
    rng=random.Random(12564)
    roots=g.pool(rng,1500,.5)
    for cut in g.cuts(rng,roots,60,lambda *u:not k.single(*u)):
        pressures(cut,st,True)
    print('contracted',st,flush=True)


if __name__=='__main__': main()
