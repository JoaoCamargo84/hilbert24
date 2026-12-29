"""Real Mix-free proofs with a prescribed total family of pieces. A formula with leaves 0..n-1, literal of leaf l is l+1 (X side), -(l+1) (Y side).
build(A,op,F): proof of Gamma,A: at op nodes (conjunctions for this side) branch, contract; each branch ends in a piece of F inside its clause."""
import sys
sys.path.insert(0,'.')
import gen as G, fast as F
def lits(t,s): return s*(t+1) if isinstance(t,int) else ((('&' if t[0]=='&' else '|') if s>0 else ('|' if t[0]=='&' else '&')),lits(t[1],s),lits(t[2],s))
def piece(ls):
    """Mix-free proof with roots for the literals in ls and one context formula, connected"""
    x=None
    for a in ls:
        y=G.ax(a)
        i=[r for r,f in y.roots.items() if f==-a][0] if True else None
        if x is None: x=y; cx=i; continue
        f=('&',x.roots[cx],y.roots[i]); x=G.tensor(x,cx,y,i,f); cx=max(x.roots)
    return x
def merge(x,forms):
    """contract equal roots among the given formulas"""
    for f in forms:
        while True:
            r=[i for i,g in x.roots.items() if g==f]
            if len(r)<2: break
            x=G.ctr(x,r[0],r[1])
    return x
def build(A,s,fam,op):
    """sequent proof of clause branching. returns proof with one root lits(A,s)"""
    def go(todo,cl):
        """todo: list of subtrees still to treat, cl: leaves collected. returns proof whose roots contain the literals used, subtrees used"""
        todo=list(todo)
        for k,t in enumerate(todo):
            if isinstance(t,int): continue
            rest=todo[:k]+todo[k+1:]
            if t[0]==op:
                x=go(rest+[t[1]],cl); a=lits(t[1],s)
                if a not in x.roots.values(): return x
                y=go(rest+[t[2]],cl); b=lits(t[2],s)
                if b not in y.roots.values(): return y
                i=[r for r,f in x.roots.items() if f==a][0]; j=[r for r,f in y.roots.items() if f==b][0]
                z=G.tensor(x,i,y,j,('&',a,b)); return merge(z,[lits(q,s) for q in rest]+[('&',a,b)])
            x=go(rest+[t[1],t[2]],cl); a,b=lits(t[1],s),lits(t[2],s); f=('|',a,b)
            ia=[r for r,g in x.roots.items() if g==a]; ib=[r for r,g in x.roots.items() if g==b]
            if ia and ib: x=G.par(x,ia[0],ib[0],f)
            elif ia: x=G.weak(x,ia[0],0,f)
            elif ib: x=G.weak(x,ib[0],1,f)
            return merge(x,[f])
        c=frozenset(todo); p=[q for q in fam if q<=c]
        return piece([s*(l+1) for l in sorted(min(p,key=lambda q:(-len(q),sorted(q))))])
    return go([A],[])
def start(A,XF,YF):
    x=build(A,1,[frozenset(p) for p in XF],'&'); y=build(A,-1,[frozenset(p) for p in YF],'|')
    out=[]
    for z,s in ((x,1),(y,-1)):
        r=[i for i,f in z.roots.items() if f==lits(A,s)]; assert len(r)==1,(z.roots,)
        out.append((z,r[0]))
    (x,i),(y,j)=out
    return x,i,y,j
if __name__=='__main__':
    A=('|',('&',0,1),('&',2,3)); XF=[[0,2],[0,3],[1,3],[2]]; YF=[[0,1],[2,3]]
    x,i,y,j=start(A,XF,YF)
    for z in (x,y): print(z.n,'links',z.roots); print([ (z.loc[2*k],z.loc[2*k+1]) for k in range(z.n)])
