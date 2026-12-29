"""Random Mix-free proofs from random strategy trees: any branching order, any piece inside the clause of the branch,
extra contraction by branching again on a formula already treated."""
import sys,random
sys.path.insert(0,'.')
import gen as G, fast as F
from real import lits,merge
def piece(rng,ls,extra=.25):
    """connected proof with the roots ls (literals, X or Y side) and one or more context formulas"""
    ls=list(ls); rng.shuffle(ls); x=None; cx=None
    for a in ls:
        y=G.ax(a); i=[r for r,f in y.roots.items() if f==-a][0]
        if x is None: x,cx=y,i
        else: x=G.tensor(x,cx,y,i,('&',x.roots[cx],y.roots[i])); cx=max(x.roots)
        if rng.random()<extra:
            # a fresh unit of context: tensor with an axiom on a fresh-looking literal
            b=rng.choice((7,8)); y=G.ax(b); i=[r for r,f in y.roots.items() if f==b][0]
            x=G.tensor(x,cx,y,i,('&',x.roots[cx],b)); cx=max(x.roots)
    return x
def link(a): return G.ax(a)
def build(rng,A,s,op,p,again=.15,single=.3):
    """Mix-free proof of context, lits(A,s)"""
    def go(todo,depth):
        todo=list(todo); cmp=[k for k,t in enumerate(todo) if not isinstance(t,int)]
        if cmp and (rng.random()<.93 or not any(isinstance(t,int) for t in todo)):
            k=rng.choice(cmp); t=todo[k]; rest=todo[:k]+todo[k+1:]
            if t[0]==op:
                a,b=lits(t[1],s),lits(t[2],s)
                keep=[t] if rng.random()<again and depth<5 else []
                x=go(rest+[t[1]]+keep,depth+1); i=[r for r,f in x.roots.items() if f==a]
                if not i: return x
                y=go(rest+[t[2]],depth+1); j=[r for r,f in y.roots.items() if f==b]
                if not j: return y
                z=G.tensor(x,i[0],y,j[0],('&',a,b)); return merge(z,{repr(f):f for f in [lits(q,s) for q in rest]+[('&',a,b)]}.values())
            a,b=lits(t[1],s),lits(t[2],s); f=('|',a,b); x=go(rest+[t[1],t[2]],depth+1)
            if a==b:
                ia=[r for r,g in x.roots.items() if g==a]
                return merge(G.weak(x,ia[0],rng.randrange(2),f),[f]) if ia else x
            ia=[r for r,g in x.roots.items() if g==a]; ib=[r for r,g in x.roots.items() if g==b]
            if ia and ib: x=G.par(x,ia[0],ib[0],f)
            elif ia: x=G.weak(x,ia[0],0,f)
            elif ib: x=G.weak(x,ib[0],1,f)
            return merge(x,[f])
        c=sorted({s*(l+1) if LAB is None else s*LAB[l] for l in todo if isinstance(l,int)})
        two=[(u,w) for u in c for w in c if u==-w and u>0]
        if two and rng.random()<single:
            u,w=rng.choice(two); return G.ax(u)
        q=[u for u in c if rng.random()<p] or [rng.choice(c)]
        return piece(rng,q)
    return go([A],0)
LAB=None
def relabel(t,L): return L[t] if isinstance(t,int) else (t[0],relabel(t[1],L),relabel(t[2],L))
def sample(rng,A,L,p1,p2):
    """state for the cut on A with labels L[leaf] (nonzero ints), or None"""
    global LAB
    import real
    LAB=L; old=real.lits
    def lt(t,s): return s*L[t] if isinstance(t,int) else ((('&' if t[0]=='&' else '|') if s>0 else ('|' if t[0]=='&' else '&')),lt(t[1],s),lt(t[2],s))
    globals()['lits']=lt
    try:
        x=build(rng,A,1,'&',p1); y=build(rng,A,-1,'|',p2)
    finally: LAB=None; globals()['lits']=old
    r=[i for i,f in x.roots.items() if f==lt(A,1)]; q=[i for i,f in y.roots.items() if f==lt(A,-1)]
    if len(r)!=1 or len(q)!=1: return None
    return G.encode(x,r[0],y,q[0])
def formula(rng,n):
    from ordind import rtree,number
    return number(rtree(rng,n))
if __name__=='__main__':
    rng=random.Random(1); c=0; bad=0
    from collections import Counter
    st=Counter()
    for _ in range(3000):
        n=rng.randrange(2,6); A=formula(rng,n)
        L={l:rng.choice((1,-1,2,-2,3)) if rng.random()<.6 else 10+l for l in range(n)}
        s=sample(rng,A,L,rng.choice((.4,.7,1)),rng.choice((.4,.7,1)))
        if s is None: st['none']+=1; continue
        st['ok']+=1; st['n%d'%min(s.n,20)]+=1
        if len(F.alive(s))!=s.n: st['NOT CLOSED']+=1
    print(st)
