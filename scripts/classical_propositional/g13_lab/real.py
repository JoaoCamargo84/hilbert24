"""Real proofs from derivations, and single-skip tightness of runs."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from atomic_cut import Proof
from compound_cut import hub, dual
from hughes_cut import *
from hughes_cut import State
from unit_cut import isomorphic
def ax(l): return Proof((l,-l),{0:(0,),1:(1,)},{0:1,1:0},frozenset())
def mv(p,seq,f):
    return p._replace(seq=seq,site={u:f(s) for u,s in p.site.items()})
def tag(p,t): return p.rename({u:(t,u) for u in p.site})
def num(p): return p.rename({u:i for i,u in enumerate(p.site)})
def conj(p,i,q,j):
    """last formula is p.seq[i] & q.seq[j]"""
    a,b=p.seq[i],q.seq[j]
    rp=[k for k in range(len(p.seq)) if k!=i]; rq=[k for k in range(len(q.seq)) if k!=j]
    seq=tuple(p.seq[k] for k in rp)+tuple(q.seq[k] for k in rq)+(('&',a,b),); z=len(seq)-1
    P=tag(p,0);Q=tag(q,1)
    sp={u:((z,0)+s[1:] if s[0]==i else (rp.index(s[0]),)+s[1:]) for u,s in P.site.items()}
    sq={u:((z,1)+s[1:] if s[0]==j else (len(rp)+rq.index(s[0]),)+s[1:]) for u,s in Q.site.items()}
    e={frozenset((u,v)) for u in P.site if P.site[u][0]==i for v in Q.site if Q.site[v][0]==j}
    return num(Proof(seq,{**sp,**sq},{**P.mate,**Q.mate},P.edges|Q.edges|e))
def disj(p,i,j):
    r=[k for k in range(len(p.seq)) if k not in(i,j)]; seq=tuple(p.seq[k] for k in r)+(('|',p.seq[i],p.seq[j]),); z=len(seq)-1
    return p._replace(seq=seq,site={u:((z,0)+s[1:] if s[0]==i else (z,1)+s[1:] if s[0]==j else (r.index(s[0]),)+s[1:]) for u,s in p.site.items()})
def orl(p,i,f):
    r=[k for k in range(len(p.seq)) if k!=i]; seq=tuple(p.seq[k] for k in r)+(('|',p.seq[i],f),); z=len(seq)-1
    return p._replace(seq=seq,site={u:((z,0)+s[1:] if s[0]==i else (r.index(s[0]),)+s[1:]) for u,s in p.site.items()})
def orr(p,i,f):
    r=[k for k in range(len(p.seq)) if k!=i]; seq=tuple(p.seq[k] for k in r)+(('|',f,p.seq[i]),); z=len(seq)-1
    return p._replace(seq=seq,site={u:((z,1)+s[1:] if s[0]==i else (r.index(s[0]),)+s[1:]) for u,s in p.site.items()})
def con(p,i,j):
    assert p.seq[i]==p.seq[j]
    r=[k for k in range(len(p.seq)) if k not in(i,j)]; seq=tuple(p.seq[k] for k in r)+(p.seq[i],); z=len(seq)-1
    return p._replace(seq=seq,site={u:((z,)+s[1:] if s[0] in(i,j) else (r.index(s[0]),)+s[1:]) for u,s in p.site.items()})
def merge(p):
    """contract all equal formulas"""
    while True:
        for i in range(len(p.seq)):
            for j in range(i+1,len(p.seq)):
                if p.seq[i]==p.seq[j]: p=con(p,i,j); break
            else: continue
            break
        else: return p
def size(g): return len(g.site)//2
def show(f,vw=0):
    return str(f) if isinstance(f,int) else '('+show(f[1])+f[0]+show(f[2])+')'
def steps(s):
    for z,side,t in reductions(s): yield (show(s.graph.seq[z][1]),side),t
def early(s): return s._replace(graph=num(hub(s.graph)))
