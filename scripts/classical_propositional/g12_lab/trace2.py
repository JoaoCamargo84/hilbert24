"""like tracer.trace, records the original links of each composite and the step where a copy died"""
import sys
import gen as G, fast as F, bis
def trace2(s,order,want=None,show=6,stop=False,names=None,quiet=False):
    want=want or {}; names=names or {}
    e=bis.early(s,[True]*s.n); hs=[(i,) for i in range(s.n)]; dd=[None]*s.n; nm={'':s.cuts[0]}; w=[()]*s.n
    log=[]
    for p in order:
        z=nm[p]; lit=F.lit(s.seq[z][1])
        if lit:
            res={}
            for q in (0,1):
                H=[i for i in F.side(s,z,q) if s.loc[2*i][0]==z or s.loc[2*i+1][0]==z]; res[q]=(H,[i for i in H if not e[i]])
            q=want.get(p)
            if q is None: q=min((0,1),key=lambda q:len(res[q][1]))
            log.append((p,len(res[0][0]),len(res[0][1]),len(res[1][0]),len(res[1][1]),'XY'[q]))
            if not quiet:
                print('leaf',names.get(p,p),'X %d dead %d, Y %d dead %d'%log[-1][1:5],'-> host','XY'[q])
                for q2 in (0,1):
                    seen=set()
                    for i in res[q2][1]:
                        d=(hs[i],w[i],dd[i])
                        if d in seen: continue
                        seen.add(d)
                        if len(seen)<=show: print('     dead','XY'[q2],s.loc[2*i],s.loc[2*i+1],'orig',hs[i],'word',' '.join(w[i]),'died',dd[i])
            m=(z,q)
        else: m=(z,None)
        n=names.get(p,p or 'root')
        if m[1] is None:
            fa,fb=s.seq[z][1:]; par=int(fa[0]=='&'); whole=F.side(s,z,par); conj=F.side(s,z,1-par); parts=[('W',whole)]
            for i in (0,1): parts.append((str(i),[l for l in conj if all(not(s.loc[t][0]==z and s.loc[t][1][1]==1-i) for t in (2*l,2*l+1))]))
            src=[(l,x) for x,pt in parts for l in pt]; r=F.compound(s,z)
            e2=[e[l] for l,_ in src]; h2=[hs[l] for l,_ in src]; d2=[dd[l] for l,_ in src]; w2=[w[l]+(n+'='+x,) for l,x in src]
            new=max(s.seq)+1
            for i in (0,1): nm[p+str(i)]=new+i
        else:
            q=m[1]; f1=F.side(s,z,q); f2=F.side(s,z,1-q); host=[i for i in f1 if s.loc[2*i][0]==z or s.loc[2*i+1][0]==z]; st=set(host); gs=set(i for i in f2 if s.loc[2*i][0]==z or s.loc[2*i+1][0]==z)
            r=F.literal(s,z,q); e2=[];h2=[];d2=[];w2=[]
            for i in f1:
                if i not in st: e2.append(e[i]);h2.append(hs[i]);d2.append(dd[i]);w2.append(w[i]+(n+':0',))
            for i in host:
                for g in f2:
                    e2.append(e[i] and e[g]); d2.append(dd[g] or (dd[i] and 'host')); 
                    if g in gs: h2.append((hs[i],hs[g])); w2.append(w[g]+(n+':*',))
                    else: h2.append(hs[g]); w2.append(w[g]+(n+':h',))
        e3=bis.early(r,e2); d3=[d2[i] if not e2[i] else (None if e3[i] else n) for i in range(r.n)]
        s,e=bis.quotient(r,e3); reps=bis.LASTREPS; hs=[h2[i] for i in reps]; dd=[d3[i] for i in reps]; w=[w2[i] for i in reps]
    al=F.alive(s); t=all(e[i] for i in al)
    if not quiet: print('complete run; late classes',len(al),'early',sum(e),'tight',t)
    return t,log
if __name__=='__main__':
    from realize3 import inp
    X,Y,s=inp(); NM={'':'root','0':'c','1':'v','10':'s','11':'w','110':"C'",'1100':'01','11000':'a0','11001':'a1','1101':'a2','111':"B'",'1110':'a3','1111':'a4'}
    for i in range(s.n): print(i,s.loc[2*i],s.loc[2*i+1],[j//2 for j in range(2*s.n) if s.adj[2*i]>>j&1],[j//2 for j in range(2*s.n) if s.adj[2*i+1]>>j&1])
    trace2(s,sys.argv[1].split(','),names=NM)
