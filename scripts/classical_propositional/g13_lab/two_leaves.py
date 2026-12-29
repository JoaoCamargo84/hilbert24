"""The smallest cut on 1|2 between Mix-free proofs: all eight runs, early and late."""
from real import *
# X proves 1|2 , contexts ; Y proves -1 & -2, contexts
# X = (p & q) with p over 1, q over 2 : context ~1' & ~2'
X = conj(ax(1),1,ax(2),1)       # 1, 2, (-1&-2)
print('X',[show(f) for f in X.seq], X.site)
X = disj(X,0,1)
Y = conj(ax(1),1,ax(2),1)       # 1,2,(-1&-2)
print('Y',[show(f) for f in Y.seq])
x=[i for i,f in enumerate(X.seq) if show(f)=='(1|2)'][0]
y=[i for i,f in enumerate(Y.seq) if show(f)=='(-1&-2)'][0]
s=encode(X,x,Y,y)
print([show(f) for f in s.graph.seq], s.cuts)
E=results(s,early=True); L=results(s)
print('early',sorted(size(g) for g in E),'late',sorted(size(g) for g in L))
def walk(s,path,late):
    if not s.cuts:
        yield path,size(hub(s.graph)); return
    t0 = s if late else early(s)
    for nm,t in steps(t0): yield from walk(t,path+[nm],late)
e=dict((tuple(p),k) for p,k in walk(s,[],False)); l=dict((tuple(p),k) for p,k in walk(s,[],True))
for p in l: print(p,'early',e[p],'late',l[p])
