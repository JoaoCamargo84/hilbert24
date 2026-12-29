"""Real Mix-free inputs for any prescribed family of pieces. Every piece is used: one derivation per piece, joined by context tensors."""
import gen as G, fast as F
from six3 import AX,T,Pr,W
def lt(t,s,L): return s*L[t] if isinstance(t,int) else ((('&' if t[0]=='&' else '|') if s>0 else ('|' if t[0]=='&' else '&')),lt(t[1],s,L),lt(t[2],s,L))
class D:
    """x: proof, at: subtree -> list of roots, inst: list of [piece, context root or None]"""
    def __init__(d,x,at,inst): d.x,d.at,d.inst=x,at,inst
def leafpiece(p,s,L,one):
    p=sorted(p)
    if one and len(p)==2 and L[p[0]]==-L[p[1]]:
        x,i,j=AX(s*L[p[0]]); return D(x,{p[0]:[i],p[1]:[j]},[[frozenset(p),None]])
    x=None; at={}
    for l in p:
        y,i,j=AX(s*L[l])
        if x is None: x,cx=y,j
        else: x,cx=T(x,cx,y,j)
        at[l]=[i]
    return D(x,at,[[frozenset(p),cx]])
def joinat(a,b): 
    r={k:list(v) for k,v in a.items()}
    for k,v in b.items(): r.setdefault(k,[]).extend(v)
    return r
def contract(d):
    for k,v in d.at.items():
        while len(v)>1: d.x=G.ctr(d.x,v[0],v[1]); v.pop(1)
def derive(A,s,pref,L,ones):
    """clause branching; every branch ends in the first piece of pref inside its clause"""
    op='&' if s>0 else '|'
    def go(todo):
        k=next((k for k,t in enumerate(todo) if not isinstance(t,int)),None)
        if k is None:
            c=frozenset(todo); p=next(q for q in pref if q<=c); return leafpiece(p,s,L,p in ones)
        t=todo[k]; rest=todo[:k]+todo[k+1:]
        if t[0]==op:
            d=go(rest+[t[1]])
            if t[1] not in d.at: return d
            e=go(rest+[t[2]])
            if t[2] not in e.at: return e
            contract(d); contract(e)
            x,r=T(d.x,d.at.pop(t[1])[0],e.x,e.at.pop(t[2])[0]); f=D(x,joinat(d.at,e.at),d.inst+e.inst); f.at.setdefault(t,[]).append(r); contract(f); return f
        d=go(rest+[t[1],t[2]]); a,b=t[1] in d.at,t[2] in d.at
        if not a and not b: return d
        contract(d)
        if a and b: x,r=Pr(d.x,d.at.pop(t[1])[0],d.at.pop(t[2])[0])
        elif a: x,r=W(d.x,d.at.pop(t[1])[0],0,lt(t[2],s,L))
        else: x,r=W(d.x,d.at.pop(t[2])[0],1,lt(t[1],s,L))
        d.x=x; d.at.setdefault(t,[]).append(r); contract(d); return d
    return go([A])
def realize(A,s,fam,L,ones):
    fam=[frozenset(p) for p in fam]; done=set(); acc=None
    for p in sorted(fam,key=lambda p:(-len(p),sorted(p))):
        if p in done: continue
        d=derive(A,s,[p]+[q for q in fam if q!=p],L,ones)
        done|={q for q,_ in d.inst}
        if acc is None: acc=d; continue
        # join by a context tensor between instances of a common piece with a context
        best=None
        for i,(q,c) in enumerate(acc.inst):
            for j,(q2,c2) in enumerate(d.inst):
                if q==q2 and c is not None and c2 is not None: best=(i,j)
        if best is None: return None
        i,j=best; x,r=T(acc.x,acc.inst[i][1],d.x,d.inst[j][1])
        acc.inst[i][1]=r; ins=acc.inst+[z for k,z in enumerate(d.inst) if k!=j]
        acc=D(x,joinat(acc.at,d.at),ins); contract(acc)
    if A not in acc.at: return None
    return acc.x,acc.at[A][0],done
def closed_ok(s): return len(F.alive(s))==s.n
if __name__=='__main__':
    from chi import joins
    f=lambda *a:[frozenset(x) for x in a]
    A=('|',5,('|',('&',('&',0,1),2),('&',3,4))); L={5:1,0:-1,1:2,3:-2,2:3,4:-3}
    X=realize(A,1,f((0,5),(0,),(1,3),(2,4),(3,),(4,)),L,set(f((0,5),(1,3),(2,4))))
    Y=realize(A,-1,f((0,1,2),(1,2),(2,),(3,4),(4,),(5,)),L,set())
    s=G.encode(X[0],X[1],Y[0],Y[1]); print(X[0].n,Y[0].n,closed_ok(s),sorted(map(sorted,X[2])),sorted(map(sorted,Y[2])),'chi',s.n-joins(s))
