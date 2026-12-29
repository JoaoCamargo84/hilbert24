// Fast necessary conditions for a tight connectives-first run of g|V, g linked to the leaf v (leaf 0) of V.
// Pieces may share couples.  cf m seed seconds maxpieces period
#include "core.h"
int build(vector<int> ls,int op){ if(ls.size()==1){T.push_back({-1,-1,-1,ls[0],-1,(M)1<<ls[0]});return T.size()-1;}
  shuffle(ls.begin(),ls.end(),R); int k=1+R()%(ls.size()-1); if(R()%3==0) k=1; vector<int>a(ls.begin(),ls.begin()+k),b(ls.begin()+k,ls.end());
  int x=build(a,(R()%4)?1-op:op),y=build(b,(R()%4)?1-op:op); T.push_back({op,x,y,-1,-1,T[x].mask|T[y].mask}); int v=T.size()-1; T[x].par=v;T[y].par=v; return v;}
vector<int> oc,ol; int birthT[24];
bool fam(){ M tx=0,ty=0; for(auto&p:P) (p.s?ty:tx)|=p.u; M all=(1u<<n)-1; if((tx|1)!=all||ty!=all||!(tx&1)) return false; for(int s=0;s<2;s++) for(M c:CL[s]){ bool h=(s==0&&(c&1)); for(auto&p:P) if(p.s==s&&!(p.u&~c)){h=true;break;} if(!h) return false; } return true; }
bool okC(){ vector<int> pos(T.size(),99); for(size_t i=0;i<oc.size();i++) pos[oc[i]]=i; for(int v:oc) if(T[v].par>=0&&pos[T[v].par]>pos[v]) return false; return true; }
vector<MS> cur,nx; double parts[4];
double en(){ np=P.size(); for(int z=0;z<n;z++) for(int s=0;s<2;s++){ over[z][s]=0; for(int p=0;p<np;p++) if(P[p].s==s&&(P[p].u>>z&1)) over[z][s]|=1u<<p; }
  int mm=1<<n; static vector<MS> F; F.assign(mm,0); for(int z=0;z<mm;z++) for(int i=0;i<np;i++) if(P[i].s==0? (P[i].u&z)==0 : (P[i].u&~z)==0) F[z]|=1u<<i;
  need=0; { vector<MS> un; vector<int> idx(mm); iota(idx.begin(),idx.end(),0); sort(idx.begin(),idx.end(),[&](int a,int b){return __builtin_popcount(F[a])<__builtin_popcount(F[b]);}); for(int i:idx){ if(!F[i]) return 1e9; bool mn=true; for(MS q:un) if(!(q&~F[i])){ mn=false; break; } if(mn){ un.push_back(F[i]); need|=F[i]; } } }
  crit=0; L=0; for(int z=0;z<n;z++){ MS ov=over[z][0]|over[z][1]; if(need&ov) L|=1u<<z; for(int a=0;a<mm;a++) if(!(F[a]&~ov)){ crit|=1u<<z; break; } }
  parts[0]=parts[1]=parts[2]=parts[3]=0; if(L&1) parts[0]=3+0.5*__builtin_popcount(need&(over[0][0]|over[0][1])); double E=parts[0]; if(E>cap) return E;
  int k=oc.size(); memset(tm_,0,sizeof tm_); for(int i=0;i<k;i++) tm_[oc[i]]=i+1; sz[0]=1; for(int i=1;i<=k;i++) sz[i]=sz[i-1]*3; for(size_t v=0;v<T.size();v++) birthT[v]=T[v].par<0?0:tm_[T[v].par];
  MS all=(np>=32)?~0u:((1u<<np)-1); cur.assign(1,all); static vector<MS> comp; comp.assign(1,all);
  for(int t=1;t<=k;t++){ int c=oc[t-1]; MS dg[3]={0,0,0}; for(int d=0;d<3;d++) for(int p=0;p<np;p++) if(allowDigit(P[p],c)>>d&1) dg[d]|=1u<<p;
    nx.assign(sz[t],0); static vector<MS> nc; nc.assign(sz[t],0); for(long long q=0;q<sz[t];q++){ nx[q]=cur[q%sz[t-1]]&dg[q/sz[t-1]]; nc[q]=comp[q%sz[t-1]]&dg[q/sz[t-1]]; } cur.swap(nx); comp.swap(nc);
    // pending roots
    Rel rel; vector<pair<MS,MS>> sibs[2]; for(size_t v=0;v<T.size();v++){ bool open=T[v].op>=0&&tm_[v]<=t; if(open) continue; if(T[v].op>=0){ int s=T[v].op==1?0:1; MS a=0,b=0; for(int z=0;z<n;z++){ if(T[T[v].l].mask>>z&1)a|=over[z][s]; if(T[T[v].r].mask>>z&1)b|=over[z][s]; } sibs[s].push_back({a,b}); }
      if(T[v].par>=0&&tm_[T[v].par]<=t){ MS a=0,b=0; for(int z=0;z<n;z++) if(T[v].mask>>z&1){a|=over[z][0];b|=over[z][1];} rel.push_back(make_tuple(a,b,sz[tm_[T[v].par]])); } }
    long long K=sz[t]; static vector<MS> un; bool ch=true; while(ch){ ch=false; for(auto&r:rel){ long long dv=get<2>(r),Q=K/dv; MS ma=get<0>(r),mb=get<1>(r); for(long long q=0;q<Q;q++){ MS o=0; for(long long i=0;i<dv;i++) o|=cur[q*dv+i]; MS kill=0; if(!(o&mb)) kill|=ma; if(!(o&ma)) kill|=mb; if(o&kill){ ch=true; for(long long i=0;i<dv;i++) cur[q*dv+i]&=~kill; } } }
      for(int s=0;s<2;s++) for(auto&q:sibs[s]) for(long long i=0;i<K;i++){ MS b=cur[i]; if((b&q.first)&&!(b&q.second)){ cur[i]&=~q.first; ch=true; } else if((b&q.second)&&!(b&q.first)){ cur[i]&=~q.second; ch=true; } } }
    long long tot=0,dead=0; for(long long q=0;q<K;q++){ tot+=__builtin_popcount(comp[q]&need); dead+=__builtin_popcount(comp[q]&need&~cur[q]); } if(tot) parts[1]+=(double)dead/tot; 
    if(verbose&&dead) printf("   after %s: %lld of %lld needed copies dead\n",show(c).c_str(),dead,tot); if(E+parts[1]>cap) return E+parts[1]; }
  E+=parts[1]; long long K=sz[k]; M cut=0; static vector<char> pr; 
  for(int w:ol){ int nd=leafnode[w]; long long dv=sz[birthT[nd]],Q=K/dv; MS av[2]={0,0}; for(int p=0;p<np;p++) if((P[p].u>>w&1)&&!(P[p].u&cut)) av[P[p].s]|=1u<<p;
    pr.assign(2*Q,0); for(long long q=0;q<Q;q++){ MS o=0; for(long long i=0;i<dv;i++) o|=cur[q*dv+i]; pr[2*q]=(o&av[0])!=0; pr[2*q+1]=(o&av[1])!=0; }
    // raw copies in which the leaf is visible for side s
    if(!(crit>>w&1)||w==0){ double best=9; for(int s=0;s<2;s++){ if(w==0&&s==0) continue; long long h=0,dd=0; for(long long q=0;q<K;q++){ bool vis=true; long long r=q; for(int i=0;i<k&&vis;i++,r/=3){ int c=oc[i]; if(T[c].mask>>w&1){ int d=r%3; bool conj=(T[c].op==1)==(s==0); int a=!conj?0:((T[T[c].l].mask>>w&1)?1:2); if(a!=d) vis=false; } } if(!vis) continue; h++; if(!(cur[q]&av[s])) dd++; if(!pr[2*(q/dv)+1-s]) dd++; }
        double e=h?dd/(2.0*h)+0.1*(dd>0):1; best=min(best,e); if(verbose) printf("   leaf %d side %c: %lld of %lld\n",w+1,s?'Y':'X',dd,2*h); } parts[2]+=best; }
    for(int p=0;p<np;p++) if((need>>p&1)&&(P[p].u>>w&1)&&!(P[p].u&cut)){ long long h=0,dd=0; for(long long q=0;q<K;q++) if(comp[q]>>p&1){ h++; if(!pr[2*(q/dv)+1-P[p].s]) dd++; } if(h) parts[3]+=(double)dd/h; if(verbose&&dd) printf("   leaf %d: needed %s without partner in %lld of %lld\n",w+1,pname(p).c_str(),dd,h); }
    cut|=1u<<w; if(E+parts[2]+parts[3]>cap) return E+parts[2]+parts[3]; }
  return E+parts[2]+parts[3]; }
M randsub(M cl){ M u=0; int d=15+R()%60; while(!u) for(int i=0;i<n;i++) if((cl>>i&1)&&(int)(R()%100)<d) u|=(M)1<<i; return u; }
Pc mk(int s,M u){ return Pc{s,u,false}; }
string rn(){ string o; auto f=[&](M q){ string s; for(int i=0;i<n;i++) if(q>>i&1) s+=to_string(i+1); return s; }; for(int v:oc) o+=" "+f(T[v].mask); o+=" |"; for(int w:ol) o+=" "+to_string(w+1); return o; }
int main(int c,char**a){ int nl=atoi(a[1]); R.seed(atoi(a[2])*7919+nl); double lim=atof(a[3]); int maxp=c>4?atoi(a[4]):18; double per=c>5?atof(a[5]):8; auto t0=chrono::steady_clock::now(); auto el=[&](){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}; long long ev=0,rs=0; double gb=1e18; int found=0; string bs; set<string> seen;
  while(el()<lim){ rs++; T.clear(); vector<int> ls(nl); iota(ls.begin(),ls.end(),0); root=build(ls,1); fin(); P.clear(); for(int s=0;s<2;s++) for(M cl:CL[s]){ bool h=false; for(auto&p:P) if(p.s==s&&!(p.u&~cl)) h=true; if(!h) P.push_back(mk(s,randsub(cl))); } int tr=0; while(!fam()&&tr++<300){ int s=R()%2; P.push_back(mk(s,randsub(CL[s][R()%CL[s].size()]))); if((int)P.size()>maxp) P.erase(P.begin()+R()%P.size()); } if(!fam()) continue;
    oc.clear(); vector<char> dn(T.size(),0); int nc=nl-1; while((int)oc.size()<nc){ vector<int> av; for(size_t v=0;v<T.size();v++) if(T[v].op>=0&&!dn[v]&&(T[v].par<0||dn[T[v].par])) av.push_back(v); int v=av[R()%av.size()]; dn[v]=1; oc.push_back(v); } ol=ls; shuffle(ol.begin(),ol.end(),R); cap=1e18; double E=en(); ev++; double t1=el();
    while(el()-t1<per&&el()<lim&&E>1e-12){ double temp=0.5*(1-(el()-t1)/per)+0.01; auto o0=oc,l0=ol; auto p0=P; int r=R()%12; if(r<2){ int i=R()%oc.size(),j=R()%oc.size(); if(i==j) continue; int v=oc[i]; oc.erase(oc.begin()+i); oc.insert(oc.begin()+j,v); if(!okC()){ oc=o0; continue; } } else if(r<5){ int i=R()%nl,j=R()%nl; if(i==j) continue; int v=ol[i]; ol.erase(ol.begin()+i); ol.insert(ol.begin()+j,v); }
      else { if(r<8&&(int)P.size()<maxp){ int s=R()%2; Pc p=mk(s,randsub(CL[s][R()%CL[s].size()])); if(find(P.begin(),P.end(),p)!=P.end()) continue; P.push_back(p); } else if(r<9){ P.erase(P.begin()+R()%P.size()); } else { int i=R()%P.size(); int s=P[i].s; Pc p; if(R()%2){ M u=P[i].u^((M)1<<(R()%n)); bool ok=false; if(u) for(M cl:CL[s]) if(!(u&~cl)) ok=true; if(!ok) continue; p=mk(s,u);} else p=mk(s,randsub(CL[s][R()%CL[s].size()])); if(find(P.begin(),P.end(),p)!=P.end()) continue; P[i]=p; } if(!fam()){ P=p0; continue; } }
      double u=(R()%1000000+1)/1e6; cap=E-temp*log(u); double e=en(); ev++; if(e<=cap) E=e; else { oc=o0; ol=l0; P=p0; } }
    if(E<gb){ gb=E; bs=show(root)+" X "+pcs(0)+" Y "+pcs(1)+" run"+rn(); } 
    if(E<1e-12){ bool ch=true; while(ch){ ch=false; for(size_t i=0;i<P.size();i++){ auto p0=P; P.erase(P.begin()+i); cap=1e-9; if(fam()&&en()<1e-12){ ch=true; break; } P=p0; } } string o=show(root)+" X "+pcs(0)+" Y "+pcs(1)+" run"+rn(); if(seen.insert(o).second){ found++; printf("ZERO %d pieces %s\n",(int)P.size(),o.c_str()); fflush(stdout); } } }
  printf("m=%d seed %s: %lld evaluations, %lld restarts, %d zero, best %.4f: %s\n",nl,a[2],ev,rs,found,gb,bs.c_str()); }
