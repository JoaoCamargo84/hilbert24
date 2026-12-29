"""At the last step of random runs: K = z-free hub of the late state, E = early part. Is K a strict superset of E?"""
import sys,random
import _paths
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import check_g12 as g, hughes_cut as h
import fast as F, bis
def job(a):
    part,n=a; rng=random.Random(31+part); roots=g.pool(rng,1500,.3); st=Counter()
    for cut in g.cuts(rng,roots,n,lambda *c: True):
        kind='two-sided' if g.two_sided(*cut) else 'one-sided'
        s0=F.frm(h.encode(*cut))
        for _ in range(6):
            s=s0; e=bis.early(s,[True]*s.n); ok=True
            while not (len(s.cuts)==1 and F.lit(s.seq[s.cuts[0]][1])):
                m=rng.choice(F.moves(s))
                if F.size(s,m)>3000: ok=False; break
                s,e=bis.lstep(s,e,m); e=bis.early(s,e); s,e=bis.quotient(s,e)
            if not ok or not s.cuts: st['skipped']+=1; continue
            z=s.cuts[0]
            if not F.lit(s.seq[z][1]): st['last cut compound?']+=1; continue
            K=set(F.alive(s,cutsfree=(z,))); E={i for i in range(s.n) if e[i]}
            assert E<=K
            sides=[any(s.loc[2*i][:1]+s.loc[2*i][1][:1]==(z,q) or s.loc[2*i+1][:1]+s.loc[2*i+1][1][:1]==(z,q) for i in K) for q in (0,1)]
            res=[]
            for q in (0,1):
                t,f=bis.lstep(s,e,(z,q)); f=bis.early(t,f); fl=set(F.alive(t)); r={i for i in range(t.n) if f[i]}
                res.append(fl==r)
            st[kind,'K two-sided' if all(sides) else 'K one-sided','K>E' if K>E else 'K=E','tight' if any(res) else 'not tight']+=1
    return st
if __name__=='__main__':
    T=Counter()
    with ProcessPoolExecutor(8) as ex:
        for s in ex.map(job,[(p,int(sys.argv[1])) for p in range(8)]): T+=s
    for q,v in sorted(T.items(),key=repr): print(v,q)
