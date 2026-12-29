import sys,itertools,time
import gen as G, fast as F, bis
def AX(a):
    x=G.ax(a); i,j=[q for q,_ in x.loc]; return x,i,j
def T(x,i,y,j):
    z=G.tensor(x,i,y,j,('&',x.roots[i],y.roots[j])); return z,max(z.roots)
def Pr(x,i,j):
    z=G.par(x,i,j,('|',x.roots[i],x.roots[j])); return z,max(z.roots)
def W(x,i,side,other):
    f=('|',other,x.roots[i]) if side else ('|',x.roots[i],other); z=G.weak(x,i,side,f); return z,max(z.roots)
def six():
    x13,r1,r3=AX(2); x4e,r4,_=AX(-3); S1,n34a=T(x13,r3,x4e,r4)
    x3e,r3b,_=AX(-2); x24,r2,r4b=AX(3); S2,n34b=T(x3e,r3b,x24,r4b)
    xc0,rc,r0=AX(1); T1,n01=T(xc0,r0,S1,r1); T2,n012=T(T1,n01,S2,r2)
    X=G.ctr(T2,n34a,n34b); X,b=Pr(X,n012,n34a); X,a=Pr(X,rc,b)
    def ctx(ls):
        x=None
        for l in ls:
            y,i,j=AX(l)
            if x is None: x,cx,rs=y,j,[i]
            else: x,cx=T(x,cx,y,j); rs.append(i)
        return x,rs,cx
    P1,(p0,p1,p2),_=ctx([1,-2,-3]); P1,q=Pr(P1,p0,p1); P1,q1=Pr(P1,q,p2)
    P2,(p1,p2),_=ctx([-2,-3]); P2,q=W(P2,p1,1,1); P2,q2=Pr(P2,q,p2)
    P3,(p2,),_=ctx([-3]); P3,q3=W(P3,p2,1,('|',1,-2))
    R=None; rs=[]
    for k in range(3):
        y,(u,v),c=ctx([2,3]); y,w=Pr(y,u,v)
        if R is None: R,cx=y,c
        else: R,cx=T(R,cx,y,c)
        rs.append(w)
    Y=R; bs=[]
    for P,q,w in ((P1,q1,rs[0]),(P2,q2,rs[1]),(P3,q3,rs[2])): Y,t=T(P,q,Y,w); bs.append(t)
    Y=G.ctr(Y,bs[0],bs[1]); Y=G.ctr(Y,bs[0],bs[2])
    z,cs,_=AX(-1); Y,d=T(z,cs,Y,bs[0])
    return X,a,Y,d
def play(s,order,hosts):
    """order: node paths; returns the move list with cut names"""
    names={():s.cuts[0]}; ms=[]; top=max(s.seq)
    for p in order:
        z=names[p]
        if p in hosts: ms.append((z,hosts[p]))
        else:
            ms.append((z,None)); n=max(names.values()) if False else None
            names[p+(0,)],names[p+(1,)]=None,None
        yield p,z
def moves_for(s,order,hosts):
    seq=dict(s.seq); names={():s.cuts[0]}; ms=[]
    for p in order:
        z=names[p]
        if p in hosts: ms.append((z,hosts[p])); del seq[z]
        else:
            ms.append((z,None)); fa,fb=seq[z][1:]; new=max(seq)+1; del seq[z]
            for i in (0,1): seq[new+i]=('&',fa[1+i],fb[1+i]); names[p+(i,)]=new+i
    return ms
c,B,b012,b01,l0,l1,l2,b34,l3,l4=(0,),(1,),(1,0),(1,0,0),(1,0,0,0),(1,0,0,1),(1,0,1),(1,1),(1,1,0),(1,1,1)
if __name__=='__main__':
    X,a,Y,d=six(); s=G.encode(X,a,Y,d)
    print('links',X.n,Y.n,'closed',len(F.alive(s))==s.n,'formula',X.roots[a])
    order=[(),B,b012,b01,c,l0,l1,l2,b34,l3,l4]
    lv=[c,l0,l1,l2,l3,l4]
    for hs in itertools.product((0,1),repeat=6):
        if hs[0]!=0: continue
        t=time.time(); r=bis.run(s,moves_for(s,order,dict(zip(lv,hs))),cap=3000)
        print(hs,r if r is None else (r[0],r[1],r[2],[(x[2],x[3]) for x in r[3]]),'%.1fs'%(time.time()-t),flush=True)
