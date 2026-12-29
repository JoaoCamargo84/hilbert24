import sys,random
import _paths
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import check_g12 as g, hughes_cut as h
import fast as F, bis
from keep import strict
from keep2 import at
def job(a):
    part,n=a; rng=random.Random(71+part); roots=g.pool(rng,1500,.3); st=Counter(); ex=[]
    for cut in g.cuts(rng,roots,n,lambda *c: True):
        s0=F.frm(h.encode(*cut)); kind='two-sided' if g.two_sided(*cut) else 'one-sided'
        for _ in range(8):
            s=s0; e=bis.early(s,[True]*s.n); good=True; first=None; k=0; ok=True
            while s.cuts:
                ms=F.moves(s); rng.shuffle(ms)
                # prefer moves that keep the run 'both or neither'
                def cls(m):
                    if m[1] is None: return 'C'
                    T=range(s.n); t=(at(s,T,m[0],0),at(s,T,m[0],1))
                    return 'both' if all(t) else 'none' if not any(t) else 'one'
                pick=[m for m in ms if cls(m)!='one']
                m=pick[0] if pick else ms[0]
                if cls(m)=='one': good=False
                if F.size(s,m)>3000: ok=False; break
                s,e=bis.lstep(s,e,m); e=bis.early(s,e); s,e=bis.quotient(s,e); k+=1
                if first is None and m[1] is not None and strict(s,e): first=k
            if not ok: st['skipped']+=1; continue
            f=set(F.alive(s)); r={i for i in range(s.n) if e[i]}
            st[kind,'all literal steps both or none' if good else 'some step one-sided','tight' if f==r else 'not tight']+=1
            if good and f==r and len(ex)<3: ex.append(cut)
    return st,ex
if __name__=='__main__':
    T=Counter(); E=[]
    with ProcessPoolExecutor(8) as ex:
        for s,e in ex.map(job,[(p,int(sys.argv[1])) for p in range(8)]): T+=s; E+=e
    for q,v in sorted(T.items(),key=repr): print(v,q)
    for x,i,y,j in E[:3]: print(x.seq,i,sorted(x.site.items()),sorted(map(sorted,x.edges)),'|',y.seq,j,sorted(y.site.items()),sorted(map(sorted,y.edges)))
