"""Along random runs of two-sided inputs: after each step, is the free hub (no cut imposes) strictly larger than the early part?"""
import sys,random
import _paths
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import check_g12 as g, hughes_cut as h
import fast as F, bis
def free(s): return set(F.alive(s,cutsfree=tuple(s.cuts)))
def job(a):
    part,n=a; rng=random.Random(41+part); roots=g.pool(rng,1500,.3); st=Counter(); ex=[]
    for cut in g.cuts(rng,roots,n,g.two_sided):
        s0=F.frm(h.encode(*cut))
        for _ in range(6):
            s=s0; e=bis.early(s,[True]*s.n); lit=False; hist=[]
            while s.cuts:
                m=rng.choice(F.moves(s))
                if F.size(s,m)>3000: hist=None; break
                s,e=bis.lstep(s,e,m); e=bis.early(s,e); s,e=bis.quotient(s,e)
                lit|=m[1] is not None
                E={i for i in range(s.n) if e[i]}; K=free(s) if s.cuts else set(F.alive(s))
                hist.append(('L' if m[1] is not None else 'C', K>E))
            if hist is None: st['skipped']+=1; continue
            first=next(k for k,(t,_) in enumerate(hist) if t=='L')
            after=[x for _,x in hist[first:]]
            st['strict at every step from the first literal step' if all(after) else 'not strict at some step']+=1
            if not all(after) and len(ex)<3: ex.append(hist)
    return st,ex
if __name__=='__main__':
    T=Counter(); E=[]
    with ProcessPoolExecutor(8) as ex:
        for s,e in ex.map(job,[(p,int(sys.argv[1])) for p in range(8)]): T+=s; E+=e
    for q,v in sorted(T.items(),key=repr): print(v,q)
    for e in E[:6]: print(e)
