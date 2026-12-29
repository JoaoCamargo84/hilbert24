"""Exact late/early comparison on bisimulation quotients. A state is a fast.St with flags e[i]: class i is in the early state.
The hub, the early state and usability are the same for bisimilar states."""
import sys
sys.argv=sys.argv
import fast as F
from fast import St,keep,alive,side,lit
def quotient(s,e):
    n=s.n
    col=[(tuple(sorted((s.loc[2*i],s.loc[2*i+1]))),e[i]) for i in range(n)]
    ids={}; col=[ids.setdefault(c,len(ids)) for c in col]; k=len(ids)
    nb=[]
    for t in range(2*n):
        a=s.adj[t]; l=[]
        while a:
            b=a&-a; l.append(b.bit_length()-1); a^=b
        nb.append(l)
    while True:
        tokc=[(s.loc[t],col[t//2]) for t in range(2*n)]
        ti={}; tokc=[ti.setdefault(c,len(ti)) for c in tokc]
        sig=[]
        for i in range(n):
            a=(s.loc[2*i],frozenset(tokc[u] for u in nb[2*i])); b=(s.loc[2*i+1],frozenset(tokc[u] for u in nb[2*i+1]))
            sig.append((col[i],)+((a,b) if a[0]<=b[0] else (b,a)))
        ids={}; new=[ids.setdefault(x,len(ids)) for x in sig]
        if len(ids)==k: break
        col=new; k=len(ids)
    rep={}
    for i in range(n): rep.setdefault(col[i],i)
    reps=sorted(rep.values()); pos={}; globals().__setitem__('LASTREPS',reps)
    # token classes: representative's token with the same loc
    tokpos={}
    for j,i in enumerate(reps):
        for d in (0,1): tokpos[(col[i],s.loc[2*i+d])]=2*j+d
    loc=[None]*(2*len(reps)); adj=[0]*(2*len(reps))
    for j,i in enumerate(reps):
        for d in (0,1):
            t=2*i+d; loc[2*j+d]=s.loc[t]; r=0
            for u in nb[t]: r|=1<<tokpos[(col[u//2],s.loc[u])]
            adj[2*j+d]=r
    # symmetric closure (bisimulation makes it symmetric already)
    for a in range(len(adj)):
        x=adj[a]
        while x:
            b=x&-x; adj[b.bit_length()-1]|=1<<a; x^=b
    return St(s.seq,s.cuts,loc,adj),[e[i] for i in reps]
def lstep(s,e,m):
    """late step with flags of the links whose parts are early"""
    z,q=m
    if q is None:
        fa,fb=s.seq[z][1:]; par=int(fa[0]=='&')
        whole=side(s,z,par); conj=side(s,z,1-par); parts=[whole]
        for i in (0,1): parts.append([l for l in conj if all(not(s.loc[t][0]==z and s.loc[t][1][1]==1-i) for t in (2*l,2*l+1))])
        src=[l for p in parts for l in p]; r=F.compound(s,z); assert r.n==len(src)
        return r,[e[l] for l in src]
    f1=side(s,z,q); f2=side(s,z,1-q); host=[i for i in f1 if s.loc[2*i][0]==z or s.loc[2*i+1][0]==z]; hs=set(host)
    fl=[e[i] for i in f1 if i not in hs]+[e[i] and e[g] for i in host for g in f2]
    r=F.literal(s,z,q); assert r.n==len(fl); return r,fl
def early(s,e):
    a=[i for i in range(s.n) if e[i]]; k=keep(s,a); l=alive(k); out=[False]*s.n
    for i in l: out[a[i]]=True
    return out
def run(s,ms,cap=4000,trace=False):
    """returns (tight?, first leaf with a dead late host...) ; None if too big"""
    e=early(s,[True]*s.n); info=[]
    for m in ms:
        z,q=m; s,e=quotient(s,e)
        if s.n>cap: return None
        if q is not None:
            hosts=[i for i in side(s,z,q) if s.loc[2*i][0]==z or s.loc[2*i+1][0]==z]
            info.append((z,q,len(hosts),sum(1 for i in hosts if not e[i])))
        if q is None and 3*s.n>cap*8: return None
        if q is not None and F.size(s,m)>cap*8: return None
        s,e=lstep(s,e,m); e=early(s,e)
        if trace: print('  after',m,'classes',s.n,'early',sum(e))
    f=set(alive(s)); r={i for i in range(s.n) if e[i]}
    assert r<=f
    return f==r,len(f),len(r),info
