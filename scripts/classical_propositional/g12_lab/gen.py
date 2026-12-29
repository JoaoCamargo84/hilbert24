"""Random Mix-free proofs over a given formula, as (roots, tokens, adjacency)."""
import sys
import random, sys
import fast as F
def dual(f): return -f if isinstance(f,int) else ('|' if f[0]=='&' else '&',dual(f[1]),dual(f[2]))
def subs(f):
    out=[f]
    if not isinstance(f,int): out+=subs(f[1])+subs(f[2])
    return out
class P:
    """roots: dict id->formula, loc: list (id,path), adj: list of int masks; tokens 2i,2i+1 mates"""
    def __init__(s,roots,loc,adj): s.roots,s.loc,s.adj=roots,loc,adj
    @property
    def n(s): return len(s.loc)//2
CNT=[0]
def new():
    CNT[0]+=1; return CNT[0]
def ax(a):
    i,j=new(),new(); return P({i:a,j:-a},[(i,()),(j,())],[0,0])
def shift(m,k): return m<<k
def tensor(x,i,y,j,f):
    k=len(x.loc); r=new()
    loc=[(r,(0,)+p) if q==i else (q,p) for q,p in x.loc]+[(r,(1,)+p) if q==j else (q,p) for q,p in y.loc]
    A=sum(1<<t for t,(q,p) in enumerate(x.loc) if q==i); B=sum(1<<(t+k) for t,(q,p) in enumerate(y.loc) if q==j)
    adj=[a|(B if x.loc[t][0]==i else 0) for t,a in enumerate(x.adj)]+[(a<<k)|(A if y.loc[t][0]==j else 0) for t,a in enumerate(y.adj)]
    roots={q:g for q,g in list(x.roots.items())+list(y.roots.items()) if q not in (i,j)}; roots[r]=f
    return P(roots,loc,adj)
def par(x,i,j,f):
    r=new(); loc=[(r,(0,)+p) if q==i else (r,(1,)+p) if q==j else (q,p) for q,p in x.loc]
    roots={q:g for q,g in x.roots.items() if q not in (i,j)}; roots[r]=f
    return P(roots,loc,list(x.adj))
def weak(x,i,side,f):
    r=new(); loc=[(r,(side,)+p) if q==i else (q,p) for q,p in x.loc]
    roots={q:g for q,g in x.roots.items() if q!=i}; roots[r]=f
    return P(roots,loc,list(x.adj))
def ctr(x,i,j):
    loc=[(i,p) if q==j else (q,p) for q,p in x.loc]
    roots={q:g for q,g in x.roots.items() if q!=j}
    return P(roots,loc,list(x.adj))
def grow(rng,A,n,w=.25,ctxt=.35):
    """a Mix-free proof with n links and one root A, or None"""
    S=set(map(repr,[])); sub=subs(A); lits=[f for f in sub if isinstance(f,int)]
    comp=[f for f in sub if not isinstance(f,int)]
    ps=[ax(rng.choice(lits)) for _ in range(n)]
    def unary(x,times):
        for _ in range(times):
            mv=[]
            ids=list(x.roots)
            for i in ids:
                for j in ids:
                    if i<j and x.roots[i]==x.roots[j]: mv+=[('c',i,j)]*3
                    if i!=j:
                        for f in comp:
                            if f[0]=='|' and f[1]==x.roots[i] and f[2]==x.roots[j]: mv+=[('p',i,j,f)]*3
                if rng.random()<w:
                    for f in comp:
                        if f[0]=='|':
                            for s in (0,1):
                                if f[1+s]==x.roots[i]: mv.append(('w',i,s,f))
            if not mv: break
            m=rng.choice(mv)
            x=ctr(x,m[1],m[2]) if m[0]=='c' else par(x,m[1],m[2],m[3]) if m[0]=='p' else weak(x,m[1],m[2],m[3])
        return x
    while len(ps)>1:
        ps=[unary(x,rng.randrange(3)) for x in ps]
        a,b=rng.sample(range(len(ps)),2); x,y=ps[a],ps[b]
        good=[(i,j,f) for i in x.roots for j in y.roots for f in comp if f[0]=='&' and f[1]==x.roots[i] and f[2]==y.roots[j]]
        if good and rng.random()>ctxt: i,j,f=rng.choice(good)
        else:
            c=[(i,j) for i in x.roots for j in y.roots if x.roots[i]!=A and y.roots[j]!=A]
            if not c: return None
            i,j=rng.choice(c); f=('&',x.roots[i],y.roots[j])
        z=tensor(x,i,y,j,f)
        ps=[p for k,p in enumerate(ps) if k not in (a,b)]+[z]
    x=ps[0]
    # finish: push towards A
    for _ in range(12):
        before=len(x.roots); x=unary(x,1)
    ids=[i for i,f in x.roots.items() if f==A]
    if not ids: return None
    if rng.random()<.8:
        for j in ids[1:]: x=ctr(x,ids[0],j)
    # contract other equal roots at random
    return x,ids[0]
def encode(x,i,y,j):
    """St with the cut last"""
    off={q:q for q in x.roots}
    ren={}; k=0
    for q in x.roots:
        if q!=i: ren[(0,q)]=k; k+=1
    for q in y.roots:
        if q!=j: ren[(1,q)]=k; k+=1
    z=k
    seq={ren[(0,q)]:f for q,f in x.roots.items() if q!=i}; seq.update({ren[(1,q)]:f for q,f in y.roots.items() if q!=j})
    seq[z]=('&',x.roots[i],y.roots[j])
    loc=[(z,(0,)+p) if q==i else (ren[(0,q)],p) for q,p in x.loc]+[(z,(1,)+p) if q==j else (ren[(1,q)],p) for q,p in y.loc]
    m=len(x.loc)
    A=sum(1<<t for t,(q,p) in enumerate(x.loc) if q==i); B=sum(1<<(t+m) for t,(q,p) in enumerate(y.loc) if q==j)
    adj=[a|(B if x.loc[t][0]==i else 0) for t,a in enumerate(x.adj)]+[(a<<m)|(A if y.loc[t][0]==j else 0) for t,a in enumerate(y.adj)]
    return F.St(seq,(z,),loc,adj)
def used(x,i): return {p for q,p in x.loc if q==i}
if __name__=='__main__':
    rng=random.Random(0); A=('|',('&',1,2),-1); c=0
    for _ in range(2000):
        g=grow(rng,A,rng.randrange(2,6))
        if g:
            x,i=g; c+=1
            s=F.St(x.roots,(),x.loc,x.adj)
            assert len(F.alive(s))==x.n
    print(c)
