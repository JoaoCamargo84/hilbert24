// Exact tightness test in the piece model.
#include <bits/stdc++.h>
using namespace std; typedef unsigned M; typedef unsigned MS; mt19937_64 R;
int shareAll=0; struct Nd{int op,l,r,leaf,par; M mask;}; vector<Nd> T; int n,root,nn; int leafnode[12];
string show(int v){ if(T[v].op<0) return to_string(T[v].leaf+1); return "("+show(T[v].l)+(T[v].op?"&":"|")+show(T[v].r)+")";}
struct Pc{int s; M u; bool link; bool operator==(const Pc&o)const{return s==o.s&&u==o.u&&link==o.link;}};
vector<Pc> P; int np; vector<M> CL[2]; int lab[12]; vector<int> ord; int tm_[24]; int m; long long sz[30]; int base_[30]; MS over[12][2];
void clauses(int v,int side,vector<M>&out){ if(T[v].op<0){out={T[v].mask};return;} vector<M>a,b; clauses(T[v].l,side,a);clauses(T[v].r,side,b); out.clear();
  if(T[v].op==side){for(M x:a)for(M y:b)out.push_back(x|y);}else{out=a;out.insert(out.end(),b.begin(),b.end());}}
// side 0 (X): op 0 = disjunction joins; side 1 (Y): op 1 joins
int allowDigit(const Pc&p,int v){ const Nd&d=T[v]; if(d.op<0){ if(!(p.u&d.mask)) return 3; return p.s==0?1:2; } if(!(p.u&d.mask)) return 7; bool conj=(d.op==1)==(p.s==0); if(!conj) return 1; return (p.u&T[d.l].mask?2:0)|(p.u&T[d.r].mask?4:0); }
string pname(int p){ string o=P[p].s?"Y":"X"; o+=P[p].link?"<":"{"; for(int i=0;i<n;i++) if(P[p].u>>i&1) o+=to_string(i+1); return o+(P[p].link?">":"}"); }
vector<vector<MS>> A,Ne; vector<MS> Late; vector<vector<MS>> al; M crit,L; MS need;
typedef vector<tuple<MS,MS,long long>> Rel;
void close(vector<MS>&B,long long K,const Rel&rel,int t,bool early){
  vector<pair<MS,MS>> sibs[2]; M opn[2]={0,0};
  if(early){ for(size_t v=0;v<T.size();v++) if(T[v].op>=0){ if(tm_[v]&&tm_[v]<=t) opn[T[v].op==1?0:1]|=T[v].mask; else { int s=T[v].op==1?0:1; MS a=0,b=0; for(int z=0;z<n;z++){ if(T[T[v].l].mask>>z&1)a|=over[z][s]; if(T[T[v].r].mask>>z&1)b|=over[z][s]; } sibs[s].push_back({a,b}); } } }
  static vector<MS> un; bool ch=true; while(ch){ ch=false;
    for(auto&r:rel){ long long dv=get<2>(r),Q=K/dv; un.assign(Q,0); for(long long q=0,k=0;q<Q;q++){ MS o=0; for(long long i=0;i<dv;i++,k++) o|=B[k]; un[q]=o; }
      for(long long q=0,k=0;q<Q;q++){ MS kill=0; if(!(un[q]&get<1>(r))) kill|=get<0>(r); if(!(un[q]&get<0>(r))) kill|=get<1>(r); if(kill) for(long long i=0;i<dv;i++,k++){ if(B[k]&kill){B[k]&=~kill;ch=true;} } else k+=dv; } }
    if(early) for(int s=0;s<2;s++){ MS side=0; for(int p=0;p<np;p++) if(P[p].s==s) side|=1u<<p;
      if(opn[s]==0){ for(long long k=0;k<K;k++) if((B[k]&side)&&(B[k]&side)!=side){ B[k]&=~side; ch=true; } }
      else { MS seed=0; for(int p=0;p<np;p++) if(P[p].s==s&&(P[p].u&opn[s])) seed|=1u<<p; for(long long k=0;k<K;k++){ MS S=B[k]&side; if(!S) continue; MS rch=S&seed, prev=0; while(rch!=prev){ prev=rch; for(auto&q:sibs[s]){ if(rch&q.first) rch|=S&q.second; if(rch&q.second) rch|=S&q.first; } } if(S&~rch){ B[k]&=~(S&~rch); ch=true; } } }
      for(auto&q:sibs[s]) for(long long k=0;k<K;k++){ MS b=B[k]; if((b&q.first)&&!(b&q.second)){ B[k]&=~q.first; ch=true; } else if((b&q.second)&&!(b&q.first)){ B[k]&=~q.second; ch=true; } } } } }
Rel relations(int t,bool early){ Rel rel; for(size_t v=0;v<T.size();v++){ long long dv=1; bool cut=T[v].op<0&&tm_[v]&&tm_[v]<=t; if(T[v].op<0&&!(over[T[v].leaf][0]|over[T[v].leaf][1])) continue;
    if(cut) dv=sz[tm_[v]]; else { if(!early) continue; bool pend=!(tm_[v]&&tm_[v]<=t)&&(T[v].par<0||(tm_[T[v].par]&&tm_[T[v].par]<=t)); if(!pend) continue; dv=T[v].par<0?1:sz[tm_[T[v].par]]; }
    MS a=0,b=0; for(int z=0;z<n;z++) if(T[v].mask>>z&1){a|=over[z][0];b|=over[z][1];} if(a|b) rel.push_back(make_tuple(a,b,dv)); } return rel; }
bool endOk(int p,int z,int t,long long k){ for(int l=1;l<=t;l++){ int v=ord[l-1]; if(T[v].mask>>z&1){ int dg=(k/sz[l-1])%base_[l]; const Nd&d=T[v]; int a; if(d.op<0) a=P[p].s==0?1:2; else { bool conj=(d.op==1)==(P[p].s==0); a=!conj?1:((T[d.l].mask>>z&1)?2:4);} if(!(a>>dg&1)) return false; } } return true; }
// strands of piece p over z in copy k after t steps: bit0 = some strand exists, bit1 = some strand is dead
int strand(int p,int z,int t,long long k,int depth){ if(!endOk(p,z,t,k)) return 0; bool alv=A[t][k]>>p&1; if(!P[p].link){ if(shareAll){ MS nl=0; for(int q=0;q<np;q++) if((over[z][P[p].s]>>q&1)&&!P[q].link) nl|=1u<<q; return (A[t][k]&nl)?1:3; } return alv?1:3; } int o=__builtin_ctz(P[p].u&~((M)1<<z)); if(!endOk(p,o,t,k)) return 0; int to=tm_[leafnode[o]]; if(!to||to>t) return alv?1:3; if(depth>2*n) return 0;
  long long suf=k/sz[to]; int r=0; for(int q=0;q<np;q++) if(P[q].s!=P[p].s&&(P[q].u>>o&1)) for(long long lo=0;lo<sz[to];lo++){ r|=strand(q,o,t,suf*sz[to]+lo,depth+1); if(r==3) return 3; } if((r&1)&&!alv) r|=2; return r; }
void setT(){ m=ord.size(); memset(tm_,0,sizeof tm_); for(int i=0;i<m;i++) tm_[ord[i]]=i+1; }
bool families(){ M tx=0,ty=0; for(auto&p:P) (p.s?ty:tx)|=p.u; if(tx!=ty) return false; for(int s=0;s<2;s++) for(M c:CL[s]){ bool h=false; for(auto&p:P) if(p.s==s&&!(p.u&~c)){h=true;break;} if(!h) return false; }
  // RB on finished pieces: a piece of side s touches a conjunction of s (if there is one), otherwise the side is one piece
  for(int s=0;s<2;s++){ M cj=0; for(auto&d:T) if(d.op==(s==0?1:0)) cj|=d.mask; int cnt=0; for(auto&p:P) if(p.s==s){ cnt++; if(cj&&!(p.u&cj)) return false; } if(!cj&&cnt!=1) return false; } return true; }
int verbose=0; double cap=1e18; double hostWeight=1; vector<double> hostBest; int needAll=0;
double energy(){ np=P.size(); for(int z=0;z<n;z++) for(int s=0;s<2;s++){ over[z][s]=0; for(int p=0;p<np;p++) if(P[p].s==s&&(P[p].u>>z&1)) over[z][s]|=1u<<p; }
  int mm=1<<n; static vector<MS> F; F.assign(mm,0); for(int z=0;z<mm;z++) for(int i=0;i<np;i++) if(P[i].s==0? (P[i].u&z)==0 : (P[i].u&~z)==0) F[z]|=1u<<i;
  crit=0; for(int z=0;z<n;z++){ MS ov=over[z][0]|over[z][1]; if(!ov) continue; for(int a=0;a<mm;a++) if(!(F[a]&~ov)){ crit|=1u<<z; break; } }
  sz[0]=1; for(int i=1;i<=m;i++){ base_[i]=T[ord[i-1]].op<0?2:3; sz[i]=sz[i-1]*base_[i]; }
  al.assign(m+1,{}); for(int i=1;i<=m;i++){ al[i].assign(3,0); for(int d=0;d<base_[i];d++) for(int p=0;p<np;p++) if(allowDigit(P[p],ord[i-1])>>d&1) al[i][d]|=1u<<p; }
  MS all=(np>=32)?~0u:((1u<<np)-1); A.resize(m+1); Ne.resize(m+1);
  // late hub at the end
  { vector<MS> cur(1,all),nx; for(int t=1;t<=m;t++){ nx.assign(sz[t],0); for(long long k=0;k<sz[t];k++) nx[k]=cur[k%sz[t-1]]&al[t][k/sz[t-1]]; cur.swap(nx); } Late.swap(cur); close(Late,sz[m],relations(m,false),m,false); }
  Ne[m]=Late; for(int t=m;t>0;t--){ Ne[t-1].assign(sz[t-1],0); for(long long k=0;k<sz[t];k++) Ne[t-1][k%sz[t-1]]|=Ne[t][k]; }
  need=Ne[0][0]; L=0; for(int p=0;p<np;p++) if(need>>p&1) L|=P[p].u; if(!need) return 1e9;
  if(needAll){ M tch=0; for(auto&p:P) tch|=p.u; if(tch==L) return 1e9; }
  double E=0; hostBest.assign(n,0);
  for(int t=0;t<=m;t++){ long long K=sz[t]; A[t].assign(K,all); if(t) for(long long k=0;k<K;k++) A[t][k]=A[t-1][k%sz[t-1]]&al[t][k/sz[t-1]];
    close(A[t],K,relations(t,true),t,true); long long tot=0,dead=0; for(long long k=0;k<K;k++){ tot+=__builtin_popcount(Ne[t][k]); dead+=__builtin_popcount(Ne[t][k]&~A[t][k]); } if(tot) E+=(double)dead/tot;
    if(verbose){ for(int p=0;p<np;p++){ long long a=0,b=0; for(long long k=0;k<K;k++) if(Ne[t][k]>>p&1){a++; if(!(A[t][k]>>p&1)) b++;} if(b) printf("   t=%d (after %s): needed %s dead in %lld of %lld\n",t,t?show(ord[t-1]).c_str():"start",pname(p).c_str(),b,a); } }
    if(E>cap) return E;
    if(t<m&&T[ord[t]].op<0){ int z=T[ord[t]].leaf; if(verbose&&(crit>>z&1)) printf("   cut %d: critical\n",z+1); if(!(crit>>z&1)){ double best=1; for(int s=0;s<2;s++){ long long h=0,dd=0; MS nl=0; int rep=-1; for(int p=0;p<np;p++) if((over[z][s]>>p&1)&&(!P[p].link||!shareAll)) { if(shareAll){ nl|=1u<<p; rep=p; } }
      if(shareAll){ if(nl) for(long long k=0;k<K;k++) if(endOk(rep,z,t,k)){ h++; if(!(A[t][k]&nl)) dd++; } for(int p=0;p<np;p++) if((over[z][s]>>p&1)&&P[p].link) for(long long k=0;k<K;k++){ int r=strand(p,z,t,k,0); if(r&1){ h++; if(r&2) dd++; } } }
      else for(int p=0;p<np;p++) if(over[z][s]>>p&1) for(long long k=0;k<K;k++){ int r=strand(p,z,t,k,0); if(r&1){ h++; if(r&2) dd++; } } if(verbose) printf("   cut %d: side %c hosts %lld with a dead strand %lld\n",z+1,s?'Y':'X',h,dd); if(h) best=min(best,0.05*(dd>0)+(double)dd/h); } E+=hostWeight*best; hostBest[z]=best; if(E>cap) return E; } } }
  return E; }
string pcs(int s){string o;for(auto&p:P)if(p.s==s){o+=p.link?"<":"{";for(int i=0;i<n;i++)if(p.u>>i&1)o+=to_string(i+1);o+=p.link?">":"}";}return o;}
int parse(istringstream&in){ string a; in>>a; if(a=="|"||a=="&"){int x=parse(in),y=parse(in); T.push_back({a=="&"?1:0,x,y,-1,-1,T[x].mask|T[y].mask}); int v=T.size()-1;T[x].par=v;T[y].par=v;return v;} int z=stoi(a)-1; T.push_back({-1,-1,-1,z,-1,(M)1<<z}); return T.size()-1;}
void fin(){ n=__builtin_popcount(T[root].mask); nn=n-1; for(size_t v=0;v<T.size();v++) if(T[v].op<0) leafnode[T[v].leaf]=v; clauses(root,0,CL[0]); clauses(root,1,CL[1]); }
void order_fix(){ M t=0; for(auto&p:P) t|=p.u; vector<int> o; for(int v:ord) if(T[v].op>=0||(t&T[v].mask)) o.push_back(v); for(int z=0;z<n;z++) if(t>>z&1){ int v=leafnode[z]; if(find(o.begin(),o.end(),v)==o.end()) o.push_back(v); } ord=o; setT(); }
bool order_ok(){ for(int i=0;i<m;i++){ int p=T[ord[i]].par; if(p>=0&&tm_[p]>i) return false; } return true; }
string runs(){ string o; for(int v:ord){ string s; for(int i=0;i<n;i++) if(T[v].mask>>i&1) s+=to_string(i+1); o+=" "+s; } return o; }
