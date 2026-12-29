import sys,random
import _paths
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import check_g12 as g, check_g8h as c, check_g8k as k, hughes_cut as h
def job(a):
    part,n=a; rng=random.Random(500+part); roots=g.pool(rng,1500,.3); st=Counter(); ex=[]
    cs=g.cuts(rng,roots,n,lambda *cut: True)+(k.small_cuts()[part::8] if part<8 else [])
    for cut in cs:
        s=h.encode(*cut); early=h.results(s,early=True,limit=48)
        if early is None: st['beyond']+=1; continue
        sz=sorted({c.links(z) for z in early}); kind='two-sided' if g.two_sided(*cut) else 'one-sided'
        st[kind,'one size' if len(sz)==1 else 'several sizes']+=1
        if len(sz)>1: ex.append((sz,cut))
    return st,ex[:2]
if __name__=='__main__':
    T=Counter(); E=[]
    with ProcessPoolExecutor(8) as ex:
        for s,e in ex.map(job,[(p,int(sys.argv[1])) for p in range(8)]): T+=s; E+=e
    for q,v in sorted(T.items(),key=repr): print(v,q)
    for sz,cut in E[:3]: x,i,y,j=cut; print(sz,x.seq,i,y.seq,j)
