"""Run one order (node paths, hosts chosen to avoid dead hosts when possible) and describe the dead hosts by the history of a representative."""
import sys,random
import gen as G, fast as F, bis
def hstep(s,e,hs,m,name):
    z,q=m
    if q is None:
        fa,fb=s.seq[z][1:]; par=int(fa[0]=='&')
        whole=F.side(s,z,par); conj=F.side(s,z,1-par); parts=[('W',whole)]
        for i in (0,1): parts.append(('H%d'%i,[l for l in conj if all(not(s.loc[t][0]==z and s.loc[t][1][1]==1-i) for t in (2*l,2*l+1))]))
        src=[(l,hs[l]+[name+'='+nm+('(X conj)' if par==1 else '(Y conj)')]) for nm,p in parts for l in p]
        r=F.compound(s,z); return r,[e[l] for l,_ in src],[h for _,h in src]
    f1=F.side(s,z,q); f2=F.side(s,z,1-q); host=[i for i in f1 if s.loc[2*i][0]==z or s.loc[2*i+1][0]==z]; st=set(host)
    fl=[(e[i],hs[i]+[name+'=base']) for i in f1 if i not in st]+[(e[i] and e[g],hs[g]+['%s=world of [%s]'%(name,'')]) for i in host for g in f2]
    r=F.literal(s,z,q); return r,[a for a,_ in fl],[b for _,b in fl]
def quot(s,e,hs):
    r,f=bis.quotient(s,[ (x) for x in e]); return r,f
def trace(s,order,want,show=3):
    e=bis.early(s,[True]*s.n); hs=[[] for _ in range(s.n)]; nm={'':s.cuts[0]}
    for p in order:
        z=nm[p]; lit=F.lit(s.seq[z][1])
        if lit:
            res={}
            for q in (0,1):
                H=[i for i in F.side(s,z,q) if s.loc[2*i][0]==z or s.loc[2*i+1][0]==z]
                res[q]=(H,[i for i in H if not e[i]])
            q=want.get(p)
            if q is None: q=min((0,1),key=lambda q:(len(res[q][1]),))
            print('leaf',p,'X hosts %d dead %d, Y hosts %d dead %d'%(len(res[0][0]),len(res[0][1]),len(res[1][0]),len(res[1][1])),'-> host','XY'[q])
            for q2 in (0,1):
                seen=set()
                for i in res[q2][1]:
                    d=(tuple(sorted((s.loc[2*i],s.loc[2*i+1]))),tuple(hs[i]))
                    if d in seen: continue
                    seen.add(d)
                    if len(seen)<=show and (res[q][1]): print('     dead','XY'[q2],s.loc[2*i],s.loc[2*i+1],hs[i])
            if res[q][1]: return p
            m=(z,q)
        else: m=(z,None)
        s2,e2,h2=hstep(s,e,hs,m,p or 'root'); 
        if m[1] is None:
            new=max(s.seq)+1
            for i in (0,1): nm[p+str(i)]=new+i
        e2=bis.early(s2,e2)
        # quotient keeping a history of the representative
        q,f=bis.quotient(s2,e2)
        # recover representatives: bis keeps the first member of every class in order
        reps=[]; 
        # recompute partition representatives by matching (quotient keeps increasing order of indices)
        s,e,hs=requot(s2,e2,h2)
    print('complete run; tight',all(e[i] for i in F.alive(s))); return None
def requot(s,e,hs):
    orig=bis.St
    # tag the links through loc order: run quotient on a copy whose reps are found by identity of loc objects
    n=s.n
    import copy
    r,f=bis.quotient(s,e); 
    return r,f,[hs[i] for i in bis.LASTREPS]
