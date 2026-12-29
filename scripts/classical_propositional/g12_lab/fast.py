"""Fast states: tokens 2i,2i+1 are mates. loc = tuple, adj = bitmask list."""
import sys
import _paths
class St:
    __slots__=('seq','cuts','loc','adj')
    # seq: dict root->formula ; cuts: tuple of roots ; loc: list of (root,path tuple)
    def __init__(s,seq,cuts,loc,adj): s.seq,s.cuts,s.loc,s.adj=seq,cuts,loc,adj
    @property
    def n(s): return len(s.loc)//2
def lit(f): return isinstance(f,int)
def frm(state):
    g=state.graph; toks=[]; idx={}
    for u in g.site:
        if u not in idx:
            idx[u]=len(toks); toks.append(u); idx[g.mate[u]]=len(toks); toks.append(g.mate[u])
    adj=[0]*len(toks)
    for e in g.edges:
        a,b=tuple(e); adj[idx[a]]|=1<<idx[b]; adj[idx[b]]|=1<<idx[a]
    return St(dict(enumerate(g.seq)),tuple(state.cuts),[ (g.site[u][0],tuple(g.site[u][1:])) for u in toks],adj)
def keep(s,ls):
    """restrict to the links in list ls"""
    pos={}; 
    for k,i in enumerate(ls): pos[2*i]=2*k; pos[2*i+1]=2*k+1
    m=0
    for t in pos: m|=1<<t
    loc=[None]*(2*len(ls)); adj=[0]*(2*len(ls))
    for t,k in pos.items():
        loc[k]=s.loc[t]; a=s.adj[t]&m; r=0
        while a:
            l=a&-a; r|=1<<pos[l.bit_length()-1]; a^=l
        adj[k]=r
    return St(s.seq,s.cuts,loc,adj)
def alive(s,cutsfree=()):
    """links in the hub. cutsfree: cut roots whose top conjunction imposes nothing"""
    n=len(s.loc); live=(1<<n)-1
    # group requirement: token t at root r path p needs, for every conj position on its path, a neighbour on the other side
    req=[]
    masks={}
    for t in range(n):
        r,p=s.loc[t]
        for k in range(len(p)): masks.setdefault((r,p[:k+1]),0); masks[(r,p[:k+1])]|=1<<t
    for t in range(n):
        r,p=s.loc[t]; f=s.seq[r]; l=[]
        for k in range(len(p)):
            if f[0]=='&' and not (k==0 and r in cutsfree): l.append(s.adj[t]&masks.get((r,p[:k]+(1-p[k],)),0))
            f=f[1+p[k]]
        req.append(l)
    todo=True
    while todo:
        todo=False
        for t in range(0,n,2):
            if live>>t&1 and (any(not m&live for m in req[t]) or any(not m&live for m in req[t+1])):
                live&=~(3<<t); todo=True
    return [t//2 for t in range(0,n,2) if live>>t&1]
def hub(s,cutsfree=()):
    a=alive(s,cutsfree)
    return s if len(a)==s.n else keep(s,a)
def side(s,z,q):
    """projection of cut z to side q: keep conj root shape, delete links touching side 1-q"""
    return [i for i in range(s.n) if s.loc[2*i][:1]+s.loc[2*i][1][:1]!=(z,1-q) and s.loc[2*i+1][:1]+s.loc[2*i+1][1][:1]!=(z,1-q)]
def literal(s,z,q):
    f1=side(s,z,q); f2=side(s,z,1-q)
    host={}  # link -> token index of host token
    for i in f1:
        for t in (2*i,2*i+1):
            if s.loc[t][0]==z: host[i]=t
    loc=[];places=[]  # new tokens: ('o',t) or ('c',y,t)
    for i in f1:
        if i not in host: places+= [(None,2*i),(None,2*i+1)]
    for i in f1:
        if i in host:
            for g in f2: places+=[(i,2*g),(i,2*g+1)]
    pos={p:k for k,p in enumerate(places)}
    real=[]
    rep={} # base place -> bitmask of new tokens sitting there
    for k,(y,t) in enumerate(places):
        if y is not None and s.loc[t][0]==z:
            m=host[y]^1; p=(None,m)
        else: p=(y,t)
        real.append(p); rep[p]=rep.get(p,0)|1<<k
    loc=[s.loc[p[1]] for p in real]
    cache={}
    def nb(p):
        if p in cache: return cache[p]
        y,t=p; a=s.adj[t]; r=0
        while a:
            l=a&-a; u=l.bit_length()-1; a^=l
            r|=rep.get((y,u),0)
        cache[p]=r; return r
    adj=[nb(p) for p in real]
    seq=dict(s.seq); del seq[z]
    return St(seq,tuple(c for c in s.cuts if c!=z),loc,adj)
def compound(s,z):
    fa,fb=s.seq[z][1:]
    par=int(fa[0]=='&')   # side of the disjunction
    new=max(s.seq)+1
    c=(new,new+1)
    whole=side(s,z,par); conj=side(s,z,1-par)
    parts=[(None,whole)]
    for i in (0,1):
        parts.append((i,[l for l in conj if all(not(s.loc[t][0]==z and s.loc[t][1][1]==1-i) for t in (2*l,2*l+1))]))
    loc=[];base=[];pos={}
    for m,ls in parts:
        for l in ls:
            for t in (2*l,2*l+1):
                pos[(m,t)]=len(loc); base.append((m,t))
                r,p=s.loc[t]
                if r==z: loc.append((c[p[1]],(p[0],)+p[2:]))
                else: loc.append((r,p))
    adj=[]
    byroot={}
    for k,(m,t) in enumerate(base):
        r,p=loc[k]
        if r in c: byroot[(r,p[0])]=byroot.get((r,p[0]),0)|1<<k
    for k,(m,t) in enumerate(base):
        a=s.adj[t]; r=0
        while a:
            l=a&-a; u=l.bit_length()-1; a^=l
            j=pos.get((m,u))
            if j is None: continue
            # an edge inside z between the two sides is gone automatically; edges between the opened components vanish
            if loc[k][0] in c and loc[j][0]!=loc[k][0]: continue
            r|=1<<j
        rr,p=loc[k]
        if rr in c: r|=byroot.get((rr,1-p[0]),0)
        adj.append(r)
    seq=dict(s.seq); del seq[z]
    for i in (0,1): seq[c[i]]=('&',fa[1+i],fb[1+i])
    return St(seq,tuple(x for x in s.cuts if x!=z)+c,loc,adj)
def step(s,m):
    z,q=m
    return compound(s,z) if q is None else literal(s,z,q)
def moves(s):
    return [(z,q) for z in s.cuts for q in ((0,1) if lit(s.seq[z][1]) else (None,))]
def size(s,m):
    z,q=m
    if q is None: return 3*s.n
    f1=side(s,z,q); H=sum(1 for i in f1 if s.loc[2*i][0]==z or s.loc[2*i+1][0]==z)
    return len(f1)-H+H*len(side(s,z,1-q))
def late(s,ms,bound=10**9):
    for m in ms:
        if size(s,m)>bound: return None
        s=step(s,m)
    return len(alive(s))
