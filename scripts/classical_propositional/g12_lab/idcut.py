import gen as G, fast as F, itertools
from bistest0 import direct
def ident(f):
    """proof of f, dual f: returns P, root of f, root of dual"""
    if isinstance(f,int):
        p=G.ax(f); i,j=list(p.roots); return p,i,j
    if f[0]=='&':
        a,i,j=ident(f[1]); b,k,l=ident(f[2]); r=G.tensor(a,i,b,k,f); t=[x for x in r.roots if x not in a.roots and x not in b.roots][0]
        r2=G.par(r,j,l,G.dual(f)); t2=[x for x in r2.roots if x not in r.roots][0]; return r2,t,t2
    p,i,j=ident(G.dual(f)); return p,j,i
A=('|',1,2)
X,x1,x2=ident(A); Y,y1,y2=ident(A)
s=G.encode(X,x1,Y,y2); print(s.seq,s.cuts,s.loc,[bin(a) for a in s.adj])
z=s.cuts[0]
s1=F.step(s,(z,None)); print(s1.cuts,s1.n,F.alive(s1),s1.loc)
a,b=s1.cuts
for o in ((a,b),(b,a)):
    for h in itertools.product((0,1),repeat=2):
        ms=[(z,None)]+list(zip(o,h)); t=s; e=F.hub(s); sz=[]
        for m in ms: t=F.step(t,m); e=F.hub(F.step(e,m)); sz.append((t.n,len(F.alive(t)),e.n))
        print(ms,sz)
