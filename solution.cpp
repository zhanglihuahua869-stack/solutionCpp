// Codeforces 2291 A Upgraded Solver (v3.3)
// Maximize: log(Q+G) - Cost/B - 0.002*E, s.t. permutation, DAG precedence,
// position windows [L,R], and Cost <= B. Optional argv[1]: time limit (default 4.45s).
#include <bits/stdc++.h>
using namespace std;
using ll=long long;

static constexpr int MAXN=505,MAXW=16,MCAND=28,MHQ=15;
static constexpr double LZERO=-25.0;

static int N,Words=0;
static ll L0v,Bv,Qsum=0;
static int Qm[MAXN],Ov[MAXN],Pin[MAXN],Pout[MAXN];
static int OL[MAXN],OR[MAXN],CL[MAXN],CR[MAXN],Lwin[MAXN],Rwin[MAXN],Crit[MAXN];
static vector<int>Smat,Rmat,Topo,ByL[MAXN],ByR[MAXN],TOut[MAXN],TIn[MAXN];
static vector<vector<int>>Preds,Succs;
static vector<pair<int,int>>Edges;
static vector<uint8_t>DMat;
static uint32_t DB[MAXN][MAXW],AB[MAXN][MAXW];
static double OVal[MAXN],SmLog[MAXN],SidKey[MAXN];
static double AEst=1e-4,CAlph=-1.0,InvB=0.0,CSprd=0.0,AWin=500.0;
static bool SymSR=false;
static mt19937 Rng;
static chrono::steady_clock::time_point TStart;
static double TLim=4.45,SDl=4.39;

static inline double elap() { return chrono::duration<double>(chrono::steady_clock::now()-TStart).count();}
static inline double urand() { return (double)(Rng()>>8)*(1.0/16777216.0);}
static inline int rint(int lo,int hi) { return hi<=lo?lo:lo+(int)(Rng() % (uint32_t)(hi-lo+1));}
static inline int sCIdx(int sz) {
 if (sz<=1) return 0;
 if (urand()<0.62) { double u=urand();int k=(int)(u*u*sz);return k<sz?k:sz-1;}
 return (int)(Rng() % (uint32_t)sz);
}
static inline bool bTest(const uint32_t b[][MAXW],int x,int y) { return (b[x][y>>5]>>(y&31))&1u;}

struct State {
 int pi[MAXN],pos[MAXN];
 ll PO[MAXN],PP[MAXN],Gm=0,Em=0,Cost=0;
};

static void evalSt(State&st) {
 st.pi[0]=-1;st.PO[0]=st.PP[0]=0;
 for (int k=1;k<=N;++k) {
  int a=st.pi[k];st.pos[a]=k;
  st.PO[k]=st.PO[k-1]+Ov[a];st.PP[k]=st.PP[k-1]+Pin[a];
 }
 ll gm=0,em=0,T=L0v,cost=0;
 for (int k=1;k<N;++k) { int idx=st.pi[k]*N+st.pi[k+1];gm+=Smat[idx];em+=Rmat[idx];}
 for (int k=1;k<=N;++k) { int a=st.pi[k];cost+=(ll)Pin[a]*T+(ll)Pout[a]*Ov[a];T+=Ov[a];}
 st.Gm=gm;st.Em=em;st.Cost=cost;
}
static State mkSt(const vector<int>&ord) {
 State st;for (int k=0;k<N;++k) st.pi[k+1]=ord[k];evalSt(st);return st;
}
static inline void refRng(State&st,int lo,int hi) {
 for (int k=lo;k<=hi;++k) {
  int a=st.pi[k];st.pos[a]=k;
  st.PO[k]=st.PO[k-1]+Ov[a];st.PP[k]=st.PP[k-1]+Pin[a];
 }
}
static bool fValid(const State&st) {
 uint8_t seen[MAXN]={};int p[MAXN];
 for (int k=1;k<=N;++k) {
  int a=st.pi[k];
  if (a<0||a>=N||seen[a]||k<OL[a]||k>OR[a]) return false;
  seen[a]=1;p[a]=k;
 }
 for (const auto&e:Edges) if (p[e.first]>=p[e.second]) return false;
 return true;
}
static inline double logT(ll Gm) { ll b=Qsum+Gm;return b<=0?LZERO:log((double)b*0.001);}
static inline double logD(ll dGm,ll Gm) {
 if (!dGm) return 0.0;
 ll b0=Qsum+Gm,b1=b0+dGm;
 if (b0<=0||b1<=0) return logT(Gm+dGm)-logT(Gm);
 double x=(double)dGm/(double)b0;
 if (x>-0.04&&x<0.04) return x*(1.0-x*(0.5-x*((1.0/3.0)-0.25*x)));
 return log1p(x);
}
static inline double exF(const State&st,double pb) {
 double f=logT(st.Gm)-(double)st.Cost*InvB-2e-6*(double)st.Em;
 if (st.Cost>Bv) f-=pb*(double)(st.Cost-Bv)*InvB;
 return f;
}
static inline double cAlph(const State&st) { return 1.0/max(1.0,(double)(Qsum+st.Gm)*0.001);}

static bool HasBF=false,HasPW=false;
static State BF,BPW;
static double BFF=-1e100;
static ll BPWC=(ll)4e18;

static void updBest(const State&st) {
 bool wPW=(!HasPW||st.Cost<BPWC);
 bool wF=(st.Cost<=Bv&&(!HasBF||exF(st,0.0)>BFF));
 if ((!wPW&&!wF)||!fValid(st)) return;
 State chk=st;evalSt(chk);
 if (!HasPW||chk.Cost<BPWC) { BPWC=chk.Cost;BPW=chk;HasPW=true;}
 if (chk.Cost<=Bv) {
  double cf=exF(chk,0.0);
  if (!HasBF||cf>BFF) { BFF=cf;BF=chk;HasBF=true;}
 }
}

// ---- Candidate Lists (Adjacency-Filtered & Cost-Aware) ----
static bool canBeAdj(int u,int v) {
 if (u==v||bTest(AB,u,v)||Lwin[u]+1>Rwin[v]||Lwin[v]>Rwin[u]+1) return false;
 for (int w=0;w<Words;++w) if (DB[u][w]&AB[v][w]) return false;
 return true;
}
static void mkCand(double alpha,bool force=false) {
 if (!force&&CAlph>0&&fabs(alpha-CAlph)<=0.05*CAlph) return;
 CAlph=alpha;
 int Kpure=min(20,max(1,N-1)),Ktot=min(MCAND,max(1,N-1));
 double sPen=(CSprd>0.25)?min(0.02,CSprd/max(10.0,(double)N*0.6)):0.0;
 vector<pair<double,int>>pure,caw;pure.reserve(N);caw.reserve(N);
 uint8_t mk[MAXN];
 auto cmp=[](const pair<double,int>&a,const pair<double,int>&b) { return a.first>b.first;};
 auto fill=[&](vector<int>&dst,bool isOut,int nd) {
  pure.clear();caw.clear();
  for (int o=0;o<N;++o) {
   int u=isOut?nd:o,v=isOut?o:nd;
   if (!canBeAdj(u,v)) continue;
   int idx=u*N+v;
   double sc=alpha*(double)Smat[idx]*0.001-2e-6*(double)Rmat[idx];
   pure.push_back({sc,o});
   if (sPen>0.0) caw.push_back({sc-sPen*fabs(SmLog[u]-SmLog[v]),o});
  }
  int tp=min(Kpure,(int)pure.size());
  if (tp>0) partial_sort(pure.begin(),pure.begin()+tp,pure.end(),cmp);
  dst.clear();memset(mk,0,(size_t)N);
  for (int t=0;t<tp;++t) { dst.push_back(pure[t].second);mk[pure[t].second]=1;}
  if (sPen>0.0&&(int)dst.size()<Ktot&&!caw.empty()) {
   int tc=min(Ktot,(int)caw.size());partial_sort(caw.begin(),caw.begin()+tc,caw.end(),cmp);
   for (int t=0;t<tc&&(int)dst.size()<Ktot;++t) if (!mk[caw[t].second]) { dst.push_back(caw[t].second);mk[caw[t].second]=1;}
  }
  if ((int)dst.size()<Ktot&&(int)pure.size()>tp) {
   int ex=min(Ktot,(int)pure.size());partial_sort(pure.begin()+tp,pure.begin()+ex,pure.end(),cmp);
   for (int t=tp;t<ex&&(int)dst.size()<Ktot;++t) if (!mk[pure[t].second]) { dst.push_back(pure[t].second);mk[pure[t].second]=1;}
  }
  if (isOut) { int c5=min(5,tp);double s5=0;for (int t=0;t<c5;++t) s5+=pure[t].first;OVal[nd]=c5?s5/c5:0.0;}
 };
 for (int i=0;i<N;++i) { fill(TOut[i],true,i);fill(TIn[i],false,i);}
}

// ---- Exact Window Tightening & O(N log N) Modified-EDF ----
static void propCh(int*L,int*R) {
 for (int ti=0;ti<N;++ti) { int u=Topo[ti];for (int v:Succs[u]) L[v]=max(L[v],L[u]+1);}
 for (int ti=N-1;ti>=0;--ti) { int u=Topo[ti];for (int v:Succs[u]) R[u]=min(R[u],R[v]-1);}
}
static void tightWin() {
 for (int i=0;i<N;++i) { Lwin[i]=max(1,min(N,OL[i]));Rwin[i]=max(1,min(N,OR[i]));}
 propCh(Lwin,Rwin);
 for (int i=0;i<N;++i) { CL[i]=Lwin[i];CR[i]=Rwin[i];}
 int cnt[MAXN];
 for (int it=0;it<15;++it) {
  bool chg=false;
  for (int u=0;u<N;++u) {
   memset(cnt,0,sizeof(int)*(N+1));bool any=false;
   for (int w=0;w<Words;++w) { uint32_t m=DB[u][w];while (m) {++cnt[Rwin[(w<<5)+__builtin_ctz(m)]];m&=m-1;any=true;} }
   if (!any) continue;
   int acc=0,br=Rwin[u];
   for (int d=1;d<=N;++d) if (cnt[d]) { acc+=cnt[d];br=min(br,d-acc);}
   if (br<Rwin[u]) { Rwin[u]=br;chg=true;}
  }
  for (int v=0;v<N;++v) {
   memset(cnt,0,sizeof(int)*(N+1));bool any=false;
   for (int w=0;w<Words;++w) { uint32_t m=AB[v][w];while (m) {++cnt[Lwin[(w<<5)+__builtin_ctz(m)]];m&=m-1;any=true;} }
   if (!any) continue;
   int acc=0,bl=Lwin[v];
   for (int r=N;r>=1;--r) if (cnt[r]) { acc+=cnt[r];bl=max(bl,r+acc);}
   if (bl>Lwin[v]) { Lwin[v]=bl;chg=true;}
  }
  for (int a=1;a<=N;++a) {
   memset(cnt+a,0,sizeof(int)*(N-a+1));
   for (int i=0;i<N;++i) if (Lwin[i]>=a&&Rwin[i]>=a&&Rwin[i]<=N)++cnt[Rwin[i]];
   int acc=0;
   for (int b=a;b<=N;++b) {
    acc+=cnt[b];
    if (acc==b-a+1) for (int j=0;j<N;++j) {
     if (Lwin[j]>=a&&Rwin[j]>b&&Lwin[j]<=b) { Lwin[j]=b+1;chg=true;}
     else if (Lwin[j]<a&&Rwin[j]<=b&&Rwin[j]>=a) { Rwin[j]=a-1;chg=true;}
    }
   }
  }
  propCh(Lwin,Rwin);
  if (!chg) break;
 }
 bool ok=true;for (int i=0;i<N;++i) if (Lwin[i]>Rwin[i]) ok=false;
 if (!ok) for (int i=0;i<N;++i) { Lwin[i]=CL[i];Rwin[i]=CR[i];}
 for (int p=1;p<=N;++p) { ByL[p].clear();ByR[p].clear();}
 double ws=0.0;
 for (int i=0;i<N;++i) { ByL[max(1,min(N,Lwin[i]))].push_back(i);ByR[max(1,min(N,Rwin[i]))].push_back(i);ws+=Rwin[i]-Lwin[i]+1;}
 AWin=ws/max(1,N);
}
static bool canEDF(const uint8_t*pl,int sp) {
 if (sp>N) return true;
 int hp[MAXN],sz=0;
 auto push=[&](int v) { int k=++sz;while (k>1&&v<hp[k>>1]) { hp[k]=hp[k>>1];k>>=1;} hp[k]=v;};
 auto pop=[&]() {
  int res=hp[1],v=hp[sz--],k=1;
  while ((k<<1)<=sz) { int c=k<<1;if (c+1<=sz&&hp[c+1]<hp[c])++c;if (v<=hp[c]) break;hp[k]=hp[c];k=c;}
  hp[k]=v;return res;
 };
 for (int p=1;p<sp;++p) for (int u:ByL[p]) if (!pl[u]) push(Rwin[u]);
 for (int p=sp;p<=N;++p) { for (int u:ByL[p]) if (!pl[u]) push(Rwin[u]);if (!sz||pop()<p) return false;}
 return true;
}
static bool cEDF(const vector<double>&tk,bool rev,State&out) {
 using It=tuple<int,double,int>;
 vector<int>ord(N);
 if (!rev) {
  priority_queue<It,vector<It>,greater<It>>pq;
  for (int p=1;p<=N;++p) {
   for (int u:ByL[p]) pq.push({Rwin[u],tk[u],u});
   if (pq.empty()) return false;
   auto [r,t,u]=pq.top();pq.pop();
   if (r<p) return false;
   ord[p-1]=u;
  }
 } else {
  priority_queue<It>pq;
  for (int p=N;p>=1;--p) {
   for (int u:ByR[p]) pq.push({Lwin[u],-tk[u],u});
   if (pq.empty()) return false;
   auto [l,t,u]=pq.top();pq.pop();
   if (l>p) return false;
   ord[p-1]=u;
  }
 }
 out=mkSt(ord);return fValid(out);
}

// ---- O(1) Move Deltas, Feasibility & Apply ----
struct Delta { ll dGm=0,dEm=0,dCost=0;};
static inline void addE(int u,int v,int s,Delta&d) {
 if (u>=0&&v>=0) { int i=u*N+v;d.dGm+=(ll)s*Smat[i];d.dEm+=(ll)s*Rmat[i];}
}
static inline double dF(const Delta&d,const State&st,double pb) {
 double f=logD(d.dGm,st.Gm)-(double)d.dCost*InvB-2e-6*(double)d.dEm;
 ll nc=st.Cost+d.dCost;
 if (nc>Bv||st.Cost>Bv)
  f-=pb*((nc>Bv?(double)(nc-Bv):0.0)-(st.Cost>Bv?(double)(st.Cost-Bv):0.0))*InvB;
 return f;
}
static inline void bsDelta(const State&st,int p,int q,int r,Delta&d) {
 d.dGm=d.dEm=0;
 int l=p>1?st.pi[p-1]:-1,ri=r<N?st.pi[r+1]:-1;
 int a=st.pi[p],b=st.pi[q],c=st.pi[q+1],e=st.pi[r];
 addE(l,a,-1,d);addE(b,c,-1,d);addE(e,ri,-1,d);
 addE(l,c,+1,d);addE(e,a,+1,d);addE(b,ri,+1,d);
 d.dCost=(st.PO[r]-st.PO[q])*(st.PP[q]-st.PP[p-1])-(st.PO[q]-st.PO[p-1])*(st.PP[r]-st.PP[q]);
}
static inline bool bsPrec(const State&st,int p,int q,int r) {
 if (q-p+1<=r-q) {
  for (int k=p;k<=q;++k) for (int v:Succs[st.pi[k]]) if (st.pos[v]>q&&st.pos[v]<=r) return false;
 } else {
  for (int k=q+1;k<=r;++k) for (int u:Preds[st.pi[k]]) if (st.pos[u]>=p&&st.pos[u]<=q) return false;
 }
 return true;
}
static inline bool bsFeas(const State&st,int p,int q,int r) {
 int L1=q-p+1,L2=r-q;
 if (p+L2>Rwin[st.pi[p]]||q+L2>Rwin[st.pi[q]]||q+1-L1<Lwin[st.pi[q+1]]||r-L1<Lwin[st.pi[r]]) return false;
 for (int k=p+1;k<q;++k) if (k+L2>Rwin[st.pi[k]]) return false;
 for (int k=q+2;k<r;++k) if (k-L1<Lwin[st.pi[k]]) return false;
 return bsPrec(st,p,q,r);
}
static inline void applyBS(State&st,int p,int q,int r,const Delta&d) {
 rotate(st.pi+p,st.pi+q+1,st.pi+r+1);
 st.Gm+=d.dGm;st.Em+=d.dEm;st.Cost+=d.dCost;refRng(st,p,r);
}
static inline void eqDelta(const State&st,int a,int c,int L,Delta&d) {
 int b=a+L-1,e=c+L-1;
 if (b+1==c) { bsDelta(st,a,b,e,d);return;}
 d.dGm=d.dEm=0;
 int lA=a>1?st.pi[a-1]:-1,rA=st.pi[b+1],lB=st.pi[c-1],rB=e<N?st.pi[e+1]:-1;
 addE(lA,st.pi[a],-1,d);addE(st.pi[b],rA,-1,d);addE(lB,st.pi[c],-1,d);addE(st.pi[e],rB,-1,d);
 addE(lA,st.pi[c],+1,d);addE(st.pi[e],rA,+1,d);addE(lB,st.pi[a],+1,d);addE(st.pi[b],rB,+1,d);
 ll oA=st.PO[b]-st.PO[a-1],pA=st.PP[b]-st.PP[a-1],oM=st.PO[c-1]-st.PO[b],pM=st.PP[c-1]-st.PP[b];
 ll oB=st.PO[e]-st.PO[c-1],pB=st.PP[e]-st.PP[c-1];
 d.dCost=(pA-pB)*oM+(oB-oA)*pM+oB*pA-oA*pB;
}
static inline bool eqFeas(const State&st,int a,int c,int L) {
 int b=a+L-1,e=c+L-1;
 for (int t=0;t<L;++t) {
  int x=st.pi[a+t],y=st.pi[c+t];
  if (c+t<Lwin[x]||c+t>Rwin[x]||a+t<Lwin[y]||a+t>Rwin[y]) return false;
 }
 for (int t=0;t<L;++t) {
  for (int v:Succs[st.pi[a+t]]) if (st.pos[v]>b&&st.pos[v]<=e) return false;
  for (int u:Preds[st.pi[c+t]]) if (st.pos[u]>=a&&st.pos[u]<c) return false;
 }
 return true;
}
static inline void applyEq(State&st,int a,int c,int L,const Delta&d) {
 for (int t=0;t<L;++t) swap(st.pi[a+t],st.pi[c+t]);
 st.Gm+=d.dGm;st.Em+=d.dEm;st.Cost+=d.dCost;refRng(st,a,c+L-1);
}
static bool revSA(const State&st,int i,int j,Delta&d) {
 if (j<=i) return false;
 for (int k=i;k<=j;++k) { int np=i+j-k,nd=st.pi[k];if (np<Lwin[nd]||np>Rwin[nd]) return false;}
 for (int k=i;k<=j;++k) for (int u:Preds[st.pi[k]]) if (st.pos[u]>=i&&st.pos[u]<=j) return false;
 d=Delta();
 for (int k=i;k<j;++k) { int a=st.pi[k],b=st.pi[k+1];d.dGm+=(ll)Smat[b*N+a]-Smat[a*N+b];d.dEm+=(ll)Rmat[b*N+a]-Rmat[a*N+b];}
 int l=i>1?st.pi[i-1]:-1,r=j<N?st.pi[j+1]:-1;
 addE(l,st.pi[i],-1,d);addE(l,st.pi[j],+1,d);addE(st.pi[j],r,-1,d);addE(st.pi[i],r,+1,d);
 ll sO=0,sP=0,sOP=0,cs=0,pO=0;
 for (int k=i;k<=j;++k) { int nd=st.pi[k];cs+=(ll)Pin[nd]*pO;pO+=Ov[nd];sO+=Ov[nd];sP+=Pin[nd];sOP+=(ll)Ov[nd]*Pin[nd];}
 d.dCost=(sO*sP-sOP-cs)-cs;
 return true;
}

// ---- EDF-Guarded Constructions ----
struct CParams { double gW,costW,outW,urgW,critW,noise;int topK;};
static bool cGreedy(const CParams&prm,bool guard,State&out) {
 int indeg[MAXN];uint8_t pl[MAXN]={};ll pinRem=0;
 for (int i=0;i<N;++i) { indeg[i]=(int)Preds[i].size();pinRem+=Pin[i];}
 double adjS=AEst*50.0+0.002,cC=prm.costW*InvB;
 int prev=-1;vector<int>ord;ord.reserve(N);vector<pair<double,int>>cd;cd.reserve(N);
 for (int pos=1;pos<=N;++pos) {
  int urg=-1,uCnt=0;
  for (int i=0;i<N;++i) if (!pl[i]&&Rwin[i]==pos) { urg=i;++uCnt;}
  if (uCnt>1) return false;
  cd.clear();int minRN=-1,minRV=N+1;
  for (int i=0;i<N;++i) {
   if (pl[i]||indeg[i]>0||pos<Lwin[i]||pos>Rwin[i]) continue;
   if (Rwin[i]<minRV) { minRV=Rwin[i];minRN=i;}
   double sc=prm.outW*OVal[i]-cC*(double)Ov[i]*(double)(pinRem-Pin[i]);
   if (prev>=0) { int idx=prev*N+i;sc+=prm.gW*(AEst*(double)Smat[idx]*0.001-2e-6*(double)Rmat[idx]);}
   sc+=prm.urgW*adjS*(1.0-(double)(Rwin[i]-pos)/max(1,N))+prm.critW*adjS*(double)Crit[i]/max(1,N);
   cd.push_back({sc,i});
  }
  if (cd.empty()) return false;
  int pk=-1;
  if (uCnt==1) { for (const auto&c:cd) if (c.second==urg) { pk=urg;break;} if (pk<0) return false;}
  else {
   int K=min<int>(guard?max(prm.topK,6):prm.topK,(int)cd.size());
   partial_sort(cd.begin(),cd.begin()+K,cd.end(),[](const pair<double,int>&a,const pair<double,int>&b) { return a.first>b.first;});
   if (!guard) {
    if (K==1||prm.noise<=0) pk=cd[0].second;
    else {
     double mx=cd[0].first,tau=prm.noise*(mx-cd[K-1].first+adjS)+1e-18,sum=0,w[16];int kk=min(K,16);
     for (int t=0;t<kk;++t) { w[t]=exp((cd[t].first-mx)/tau);sum+=w[t];}
     double r=urand()*sum;pk=cd[kk-1].second;
     for (int t=0;t<kk;++t) { r-=w[t];if (r<=0) { pk=cd[t].second;break;} }
    }
   } else {
    int kk=min(K,12),oi[12];iota(oi,oi+kk,0);
    if (prm.noise>0&&kk>1) swap(oi[0],oi[rint(0,min(kk-1,prm.topK-1))]);
    for (int t=0;t<kk;++t) {
     int u=cd[oi[t]].second;if (u==minRN) { pk=u;break;}
     pl[u]=1;bool ok=canEDF(pl,pos+1);pl[u]=0;
     if (ok) { pk=u;break;}
    }
    if (pk<0) pk=minRN;
   }
  }
  pl[pk]=1;ord.push_back(pk);pinRem-=Pin[pk];prev=pk;
  for (int v:Succs[pk])--indeg[v];
 }
 out=mkSt(ord);return fValid(out);
}
static bool cKey(int mode,double nf,bool guard,State&out) {
 double key[MAXN]={};
 for (int i=0;i<N;++i) {
  if (mode==0) key[i]=SmLog[i];
  else if (mode==1) key[i]=SidKey[i];
  else if (mode==2) key[i]=-log((double)max(1,Pin[i]));
  else if (mode==3) key[i]=log(Ov[i]+1.0);
  else if (mode==4) key[i]=SmLog[i]+2.0*Rwin[i]/max(1,N);
  else if (mode==5) key[i]=SidKey[i]+1.5*Rwin[i]/max(1,N);
  else key[i]=-OVal[i]*10.0+0.5*Rwin[i]/max(1,N);
 }
 double mn=key[0],mx=key[0];for (int i=1;i<N;++i) { mn=min(mn,key[i]);mx=max(mx,key[i]);}
 double ns=nf*max(1e-9,mx-mn);if (ns>0) for (int i=0;i<N;++i) key[i]+=ns*urand();
 int indeg[MAXN];uint8_t pl[MAXN]={};
 for (int i=0;i<N;++i) indeg[i]=(int)Preds[i].size();
 vector<int>ord;ord.reserve(N);vector<pair<double,int>>cd;cd.reserve(N);
 for (int pos=1;pos<=N;++pos) {
  int urg=-1,uCnt=0;
  for (int i=0;i<N;++i) if (!pl[i]&&Rwin[i]==pos) { urg=i;++uCnt;}
  if (uCnt>1) return false;
  cd.clear();int minRN=-1,minRV=N+1;
  for (int i=0;i<N;++i) {
   if (pl[i]||indeg[i]>0||pos<Lwin[i]||pos>Rwin[i]||(uCnt==1&&i!=urg)) continue;
   if (Rwin[i]<minRV) { minRV=Rwin[i];minRN=i;}
   cd.push_back({key[i],i});
  }
  if (cd.empty()) return false;
  int pk=-1;
  if (!guard) pk=min_element(cd.begin(),cd.end())->second;
  else {
   int K=min<int>(10,(int)cd.size());partial_sort(cd.begin(),cd.begin()+K,cd.end());
   for (int t=0;t<K;++t) {
    int u=cd[t].second;if (u==minRN) { pk=u;break;}
    pl[u]=1;bool ok=canEDF(pl,pos+1);pl[u]=0;
    if (ok) { pk=u;break;}
   }
   if (pk<0) pk=minRN;
  }
  pl[pk]=1;ord.push_back(pk);for (int v:Succs[pk])--indeg[v];
 }
 out=mkSt(ord);return fValid(out);
}

// ---- Unified Exact Hole DP (Q <= 15, Gap-Collapsed) & LNS ----
static vector<int>MBP[MHQ+1][MHQ+1];
static void initMT() {
 for (int q=2;q<=MHQ;++q) {
  for (int p=0;p<=q;++p) MBP[q][p].clear();
  for (int m=0;m<(1<<q);++m) MBP[q][__builtin_popcount(m)].push_back(m);
 }
}
static bool holeDP(const State&st,const vector<int>&holes,double alpha,double cCoeff,State&out) {
 int q=(int)holes.size();if (q<2||q>MHQ) return false;
 int nds[MHQ],iPred[MHQ],allowH[MHQ]={},maxH[MHQ];uint8_t isH[MAXN]={};
 for (int t=0;t<q;++t) { nds[t]=st.pi[holes[t]];isH[holes[t]]=1;}
 for (int t=0;t<q;++t) {
  int x=nds[t],lo=Lwin[x],hi=Rwin[x];
  for (int u:Preds[x]) if (!isH[st.pos[u]]) lo=max(lo,st.pos[u]+1);
  for (int v:Succs[x]) if (!isH[st.pos[v]]) hi=min(hi,st.pos[v]-1);
  int mh=-1;
  for (int p=0;p<q;++p) if (holes[p]>=lo&&holes[p]<=hi) { allowH[p]|=(1<<t);mh=p;}
  if (mh<0) return false;
  maxH[t]=mh;int pm=0;
  for (int s=0;s<q;++s) if (s!=t&&bTest(AB,x,nds[s])) pm|=(1<<s);
  iPred[t]=pm;
 }
 ll fOB[MHQ],fPA[MHQ];int lF[MHQ],rF[MHQ];bool adjP[MHQ],adjN[MHQ];
 {
  ll rO=0;int hp=0;for (int k=1;k<=N&&hp<q;++k) if (k==holes[hp]) fOB[hp++]=rO;else rO+=Ov[st.pi[k]];
  ll rP=0;hp=q-1;for (int k=N;k>=1&&hp>=0;--k) if (k==holes[hp]) fPA[hp--]=rP;else rP+=Pin[st.pi[k]];
 }
 for (int p=0;p<q;++p) {
  int h=holes[p];
  lF[p]=(h>1&&!isH[h-1])?st.pi[h-1]:-1;rF[p]=(h<N&&!isH[h+1])?st.pi[h+1]:-1;
  adjP[p]=(p>0&&holes[p]==holes[p-1]+1);adjN[p]=(p+1<q&&holes[p+1]==holes[p]+1);
 }
 double cFac=cCoeff*InvB,sVal[MHQ][MHQ],pEdg[MHQ][MHQ];
 auto ev=[&](int u,int v) { return (u<0||v<0)?0.0:alpha*(double)Smat[u*N+v]*0.001-2e-6*(double)Rmat[u*N+v];};
 for (int t=0;t<q;++t) {
  int x=nds[t];
  for (int p=0;p<q;++p) sVal[p][t]=ev(lF[p],x)+ev(x,rF[p])-cFac*((double)Pin[x]*(double)fOB[p]+(double)Ov[x]*(double)fPA[p]);
  for (int s=0;s<q;++s) pEdg[t][s]=t==s?0.0:ev(nds[t],nds[s]);
 }
 int M=1<<q,mustH[MHQ];static ll sumO[1<<MHQ];sumO[0]=0;
 for (int m=1;m<M;++m) { int b=__builtin_ctz(m);sumO[m]=sumO[m^(1<<b)]+Ov[nds[b]];}
 for (int p=0;p<q;++p) { int m=0;for (int t=0;t<q;++t) if (maxH[t]<=p) m|=(1<<t);mustH[p]=m;}

 const double NEG=-1e100;
 static double dp1[1<<MHQ];static int8_t par1[1<<MHQ];
 static vector<double>dp2;static vector<int8_t>par2;
 bool anyA=false;for (int p=0;p<q;++p) if (adjP[p]) anyA=true;
 if (anyA) { size_t nd=(size_t)M*(size_t)q;if (dp2.size()<nd) { dp2.resize(nd);par2.resize(nd);} }
 for (int t=0;t<q;++t) {
  int nm=1<<t;
  if (adjN[0]) { dp2[(size_t)nm*q+t]=NEG;par2[(size_t)nm*q+t]=-1;} else { dp1[nm]=NEG;par1[nm]=-1;}
 }
 {
  int el=allowH[0],ug=mustH[0];if (ug) { if (ug&(ug-1)) return false;el&=ug;}
  while (el) {
   int t=__builtin_ctz(el);el&=el-1;if (iPred[t]) continue;
   int nm=1<<t;
   if (adjN[0]) { dp2[(size_t)nm*q+t]=sVal[0][t];par2[(size_t)nm*q+t]=-1;} else { dp1[nm]=sVal[0][t];par1[nm]=(int8_t)t;}
  }
 }
 int fullM=M-1;
 for (int p=1;p<q;++p) {
  bool prevL=adjN[p-1],curL=adjN[p];
  if (curL) for (int nm:MBP[q][p+1]) { double*r=&dp2[(size_t)nm*q];for (int m=nm;m;m&=m-1) r[__builtin_ctz(m)]=NEG;}
  else for (int nm:MBP[q][p+1]) { dp1[nm]=NEG;par1[nm]=-1;}
  int mP=mustH[p-1],mC=mustH[p];
  for (int mask:MBP[q][p]) {
   if ((mask&mP)!=mP) continue;
   int rem=fullM^mask,ug=rem&mC;if (ug&(ug-1)) continue;
   int cm=ug?(ug&allowH[p]):(rem&allowH[p]);if (!cm) continue;
   int elig=0;for (;cm;cm&=cm-1) { int t=__builtin_ctz(cm);if ((iPred[t]&mask)==iPred[t]) elig|=(1<<t);}
   if (!elig) continue;
   double so=(double)sumO[mask];
   if (!prevL) {
    double base=dp1[mask];if (base==NEG) continue;
    for (int em=elig;em;em&=em-1) {
     int t=__builtin_ctz(em),nm=mask|(1<<t);
     double val=base+sVal[p][t]-cFac*(double)Pin[nds[t]]*so;
     if (curL) { size_t i=(size_t)nm*q+t;if (val>dp2[i]) { dp2[i]=val;par2[i]=-1;} }
     else if (val>dp1[nm]) { dp1[nm]=val;par1[nm]=(int8_t)t;}
    }
   } else {
    const double*pR=&dp2[(size_t)mask*q];
    for (int lm=mask;lm;lm&=lm-1) {
     int last=__builtin_ctz(lm);double base=pR[last];if (base==NEG) continue;
     const double*pe=pEdg[last];
     for (int em=elig;em;em&=em-1) {
      int t=__builtin_ctz(em),nm=mask|(1<<t);
      double val=base+pe[t]+sVal[p][t]-cFac*(double)Pin[nds[t]]*so;
      if (curL) { size_t i=(size_t)nm*q+t;if (val>dp2[i]) { dp2[i]=val;par2[i]=(int8_t)last;} }
      else if (val>dp1[nm]) { dp1[nm]=val;par1[nm]=(int8_t)t;}
     }
    }
   }
  }
 }
 if (dp1[fullM]==NEG) return false;
 int ch[MHQ],mask=fullM,cur=par1[fullM];
 for (int p=q-1;p>=0;--p) {
  ch[p]=cur;int pm=mask^(1<<cur);if (p==0) break;
  if (!adjP[p]) cur=par1[pm];
  else if (adjN[p]) cur=par2[(size_t)mask*q+cur];
  else {
   int bL=-1;double bV=NEG;const double*pR=&dp2[(size_t)pm*q];
   for (int lm=pm;lm;lm&=lm-1) { int l=__builtin_ctz(lm);if (pR[l]!=NEG&&pR[l]+pEdg[l][cur]>bV) { bV=pR[l]+pEdg[l][cur];bL=l;} }
   if (bL<0) return false;
   cur=bL;
  }
  mask=pm;
 }
 bool diff=false;for (int p=0;p<q;++p) if (ch[p]!=p) { diff=true;break;}
 if (!diff) return false;
 out=st;for (int p=0;p<q;++p) out.pi[holes[p]]=nds[ch[p]];
 evalSt(out);return true;
}
static bool tryHDP(State&st,const vector<int>&h,double pb,bool pure=false) {
 double al=pure?0.0:cAlph(st),bF=pure?-(double)st.Cost*InvB:exF(st,pb);
 double c0=pure?1.0:(st.Cost>Bv?1.0+pb:1.0);State cd;
 if (holeDP(st,h,al,c0,cd)) {
  updBest(cd);
  if ((pure?-(double)cd.Cost*InvB:exF(cd,pb))>bF+1e-11) { st=cd;return true;}
  if (!pure&&st.Cost<=Bv&&cd.Cost>Bv) {
   double ms[2]={1.0+max(3.0,pb),1.0+max(15.0,pb*4.0)};
   for (double cm:ms) if (holeDP(st,h,al,cm,cd)) {
    updBest(cd);if (exF(cd,pb)>bF+1e-11) { st=cd;return true;}
   }
  }
 }
 return false;
}
static int segDP(State&st,double pb,double dl,int maxSw,bool pure=false) {
 if (N<3) return 0;
 int W=min(N,(N<=260||AWin<=35.0)?13:12),tot=0;vector<int>h;h.reserve(MHQ);
 for (int sw=0;sw<maxSw&&elap()<dl;++sw) {
  int stp=(sw % 2==0)?max(2,W/2):max(2,W/3),off=(sw % 3)*max(1,stp/3);
  vector<int>ss;for (int l=1+off;l+W-1<=N;l+=stp) ss.push_back(l);
  if (off>0) ss.push_back(1);
  if (ss.empty()||ss.back()+W-1<N) ss.push_back(max(1,N-W+1));
  if (sw&1) reverse(ss.begin(),ss.end());
  int imp=0;
  for (int l:ss) {
   if (elap()>dl) break;
   int cw=W;
   if (l+13<=N&&AWin<=32.0) {
    int s=0;for (int k=l;k<l+13;++k) s+=Rwin[st.pi[k]]-Lwin[st.pi[k]]+1;
    if (l+14<=N&&s<=13*9) cw=15;else if (s<=13*13) cw=14;
   }
   cw=min(cw,N-l+1);h.resize(cw);iota(h.begin(),h.end(),l);
   if (tryHDP(st,h,pb,pure)) {++imp;++tot;}
  }
  if (!imp) break;
 }
 return tot;
}
static bool ruinIns(State&st,double pb,int q,int mode,bool pure=false) {
 if (N<q+3||q<2) return false;
 double al=pure?0.0:cAlph(st),cC=pure?1.0:(st.Cost>Bv?1.0+pb:1.0);
 uint8_t rF[MAXN]={};vector<int>rem;rem.reserve(q);
 if (mode==0) {
  vector<pair<double,int>>bad;bad.reserve(N);
  for (int k=1;k<=N;++k) {
   int x=st.pi[k];double sc=0;
   if (k>1) { int i=st.pi[k-1]*N+x;sc+=al*(double)Smat[i]*0.001-2e-6*(double)Rmat[i];}
   if (k<N) { int i=x*N+st.pi[k+1];sc+=al*(double)Smat[i]*0.001-2e-6*(double)Rmat[i];}
   bad.push_back({sc+urand()*(al*40.0+0.005),x});
  }
  partial_sort(bad.begin(),bad.begin()+q,bad.end());
  for (int t=0;t<q;++t) { rF[bad[t].second]=1;rem.push_back(bad[t].second);}
 } else if (mode==1) {
  int sd=st.pi[rint(1,N)];rF[sd]=1;rem.push_back(sd);
  for (int v:TOut[sd]) if (!rF[v]&&(int)rem.size()<q) { rF[v]=1;rem.push_back(v);}
  for (int u:TIn[sd]) if (!rF[u]&&(int)rem.size()<q) { rF[u]=1;rem.push_back(u);}
  while ((int)rem.size()<q) { int x=rint(0,N-1);if (!rF[x]) { rF[x]=1;rem.push_back(x);} }
 } else {
  int l=rint(1,max(1,N-q*3+1)),r=min(N,l+max(q*3,min(N,(int)AWin))-1),tr=0;
  while ((int)rem.size()<q&&++tr<80) { int x=st.pi[rint(l,r)];if (!rF[x]) { rF[x]=1;rem.push_back(x);} }
 }
 if ((int)rem.size()<2) return false;
 vector<int>arr;arr.reserve(N);
 for (int k=1;k<=N;++k) if (!rF[st.pi[k]]) arr.push_back(st.pi[k]);
 ll pO[MAXN],sP[MAXN];
 auto ev=[&](int u,int v) { return (u<0||v<0)?0.0:al*(double)Smat[u*N+v]*0.001-2e-6*(double)Rmat[u*N+v];};
 vector<uint8_t>dn(rem.size(),0);int rCnt=(int)rem.size();
 while (rCnt>0) {
  int len=(int)arr.size();pO[0]=0;for (int k=0;k<len;++k) pO[k+1]=pO[k]+Ov[arr[k]];
  sP[len]=0;for (int k=len-1;k>=0;--k) sP[k]=sP[k+1]+Pin[arr[k]];
  int mxS=len,mnS=0;
  for (int k=0;k<len;++k) if (k+rCnt<Lwin[arr[k]]) { mxS=k;break;}
  for (int k=len-1;k>=0;--k) if (k+2>Rwin[arr[k]]) { mnS=k+1;break;}
  int bI=-1,bS=-1,bFC=INT_MAX;double bReg=-1e100,bVal=-1e100;
  for (int ri=0;ri<(int)rem.size();++ri) {
   if (dn[ri]) continue;
   int x=rem[ri],lo=max({mnS,Lwin[x]-rCnt,0}),hi=min({mxS,Rwin[x]-1,len});
   for (int k=0;k<len;++k) { if (bTest(AB,x,arr[k])) lo=max(lo,k+1);else if (bTest(DB,x,arr[k])) hi=min(hi,k);}
   if (lo>hi) return false;
   double v1=-1e100,v2=-1e100;int s1=-1,fc=hi-lo+1;
   for (int ins=lo;ins<=hi;++ins) {
    int L=ins>0?arr[ins-1]:-1,R=ins<len?arr[ins]:-1;
    double sc=ev(L,x)+ev(x,R)-ev(L,R)-cC*(double)((ll)Pin[x]*pO[ins]+(ll)Ov[x]*sP[ins])*InvB;
    if (sc>v1) { v2=v1;v1=sc;s1=ins;} else if (sc>v2) v2=sc;
   }
   double reg=(fc==1)?1e50:(v1-v2);
   if ((fc==1&&bFC>1)||(fc==bFC&&reg>bReg)||(fc>1&&bFC>1&&(reg>bReg||(reg==bReg&&v1>bVal)))) {
    bFC=fc;bReg=reg;bVal=v1;bI=ri;bS=s1;
   }
  }
  if (bI<0||bS<0) return false;
  arr.insert(arr.begin()+bS,rem[bI]);dn[bI]=1;--rCnt;
 }
 State cd=mkSt(arr);if (!fValid(cd)) return false;
 updBest(cd);
 if ((pure?-(double)cd.Cost*InvB:exF(cd,pb))>(pure?-(double)st.Cost*InvB:exF(st,pb))+1e-11) { st=cd;return true;}
 return false;
}
static int runLNS(State&st,double pb,double dl,int maxIt,bool pure=false) {
 if (N<12) return 0;
 int imp=0;vector<int>h;h.reserve(MHQ);
 for (int it=0;it<maxIt&&elap()<dl;++it) {
  int mode=pure?(it % 2==0?0:2):(it % 3);
  if (mode==0) {
   int B=6,l1=rint(1,N-B+1),l2=-1;
   if (!pure&&urand()<0.65) {
    int u=st.pi[l1+rint(0,B-1)];
    if (!TOut[u].empty()) { int pv=st.pos[TOut[u][sCIdx((int)TOut[u].size())]];l2=max(1,min(N-B+1,pv-rint(0,B-1)));}
   }
   if (l2<0||abs(l2-l1)<B) {
    int sp=max(B+1,min(N-B,(int)(AWin*0.9))),off=rint(B,sp);
    l2=(urand()<0.5)?l1+off:l1-off;
    if (l2<1||l2+B-1>N) l2=(l1+off+B-1<=N)?l1+off:max(1,l1-off);
   }
   if (abs(l2-l1)<B) continue;
   if (l1>l2) swap(l1,l2);
   h.clear();for (int t=0;t<B;++t) h.push_back(l1+t);for (int t=0;t<B;++t) h.push_back(l2+t);
   if (tryHDP(st,h,pb,pure))++imp;
  } else if (mode==1) {
   int B=4,band=min(N,max(16,(int)(AWin*1.1))),lo=rint(1,max(1,N-band+1)),hi=min(N,lo+band-1);
   if (hi-lo+1<12) continue;
   int ls[3],ok=0;
   for (int tr=0;tr<20&&ok<3;++tr) {
    int c=rint(lo,hi-B+1);bool ov=false;
    for (int j=0;j<ok;++j) if (abs(c-ls[j])<B) ov=true;
    if (!ov) ls[ok++]=c;
   }
   if (ok<3) continue;
   sort(ls,ls+3);h.clear();
   for (int j=0;j<3;++j) for (int t=0;t<B;++t) h.push_back(ls[j]+t);
   if (tryHDP(st,h,pb,pure))++imp;
  } else if (ruinIns(st,pb,rint(5,min(12,N/4)),it % 3,pure))++imp;
 }
 return imp;
}

// ---- Exact Global Subset DP for N <= 18 ----
static bool globDP(double alpha,double cCoeff,State&out) {
 int M=1<<N,predM[20]={},elig[20];
 for (int i=0;i<N;++i) for (int u:Preds[i]) predM[i]|=(1<<u);
 vector<int>popc(M,0);vector<ll>sumO(M,0);
 for (int m=1;m<M;++m) { int b=__builtin_ctz(m),pm=m^(1<<b);popc[m]=popc[pm]+1;sumO[m]=sumO[pm]+Ov[b];}
 double ev[20][20];for (int i=0;i<N;++i) for (int j=0;j<N;++j) ev[i][j]=alpha*(double)Smat[i*N+j]*0.001-2e-6*(double)Rmat[i*N+j];
 const double NEG=-1e100;vector<double>dp((size_t)M*N,NEG);vector<int8_t>par((size_t)M*N,-1);
 double cFac=cCoeff*InvB;
 for (int mask=0;mask<M;++mask) {
  int pos=popc[mask];if (pos>=N) continue;
  int ec=0,ug=-1,uCnt=0;
  for (int j=0;j<N;++j) { if (mask&(1<<j)) continue;if (Rwin[j]<pos+1) { uCnt=2;break;} if (Rwin[j]==pos+1) { ug=j;++uCnt;} }
  if (uCnt>1) continue;
  if (uCnt==1) { if ((predM[ug]&mask)==predM[ug]&&pos+1>=Lwin[ug]) elig[ec++]=ug;}
  else for (int j=0;j<N;++j) if (!(mask&(1<<j))&&(predM[j]&mask)==predM[j]&&pos+1>=Lwin[j]&&pos+1<=Rwin[j]) elig[ec++]=j;
  if (!ec) continue;
  if (!mask) { for (int t=0;t<ec;++t) dp[(size_t)(1<<elig[t])*N+elig[t]]=0.0;continue;}
  double so=(double)sumO[mask];
  for (int lm=mask;lm;lm&=lm-1) {
   int last=__builtin_ctz(lm);double cur=dp[(size_t)mask*N+last];if (cur==NEG) continue;
   for (int t=0;t<ec;++t) {
    int j=elig[t];double val=cur+ev[last][j]-cFac*(double)Pin[j]*so;
    size_t i=(size_t)(mask|(1<<j))*N+j;if (val>dp[i]) { dp[i]=val;par[i]=(int8_t)last;}
   }
  }
 }
 int full=M-1,bL=-1;double bV=NEG;
 for (int l=0;l<N;++l) if (dp[(size_t)full*N+l]>bV) { bV=dp[(size_t)full*N+l];bL=l;}
 if (bL<0||bV==NEG) return false;
 vector<int>ord(N);int mask=full,cur=bL;
 for (int k=N-1;k>=0;--k) { ord[k]=cur;int p=par[(size_t)mask*N+cur];mask^=(1<<cur);cur=p;}
 out=mkSt(ord);return fValid(out);
}

// ---- Guided First-Improvement Descent + Complete Best-Improvement LS ----
static void fastLS(State&st,double pb,double dl,bool pure=false) {
 if (N<3) return;
 auto evalDF=[&](const Delta&d) { return pure?-(double)d.dCost*InvB:dF(d,st,pb);};
 int ord[MAXN];iota(ord,ord+N,1);
 for (int sw=0;sw<12&&elap()<dl;++sw) {
  int mv=0;
  for (int k=N-1;k>0;--k) swap(ord[k],ord[rint(0,k)]);
  for (int oi=0;oi<N;++oi) {
   int a=ord[oi],u=st.pi[a],bT=-1,bA=0,bB=0,bC=0;double bDF=1e-11;Delta bD,d;
   auto tryBS=[&](int p,int q,int r) {
    if (p<1||p>q||q>=r||r>N) return;
    bsDelta(st,p,q,r,d);double df=evalDF(d);
    if (df<=bDF||!bsFeas(st,p,q,r)) return;
    bT=0;bA=p;bB=q;bC=r;bDF=df;bD=d;
   };
   if (!pure) {
    for (int t=0;t<min(16,(int)TOut[u].size());++t) {
     int b=st.pos[TOut[u][t]];if (b==a+1) continue;
     if (a<b-1) {
      int p=a+1,q=b-1;
      for (int r=b;r<=min(N,b+5);++r) tryBS(p,q,r);
      for (int z:TIn[st.pi[p]]) if (st.pos[z]>=b) tryBS(p,q,st.pos[z]);
      for (int p3=max(1,a-5);p3<=a;++p3) tryBS(p3,a,b-1);
     } else if (b<a) {
      int q1=min(a-1,b+4),q2=max(q1+1,a-4);
      for (int q=b;q<=q1;++q) tryBS(b,q,a);
      for (int q=q2;q<a;++q) tryBS(b,q,a);
     }
     if (a<N) {
      int i1=min(a+1,b),j1=max(a+1,b);
      if (i1<j1) {
       eqDelta(st,i1,j1,1,d);double df=evalDF(d);
       if (df>bDF&&eqFeas(st,i1,j1,1)) { bT=1;bA=i1;bB=j1;bC=1;bDF=df;bD=d;}
      }
     }
    }
   } else {
    for (int j=max({1,Lwin[u],a-30});j<a;++j) tryBS(j,a-1,a);
    for (int j=a+1;j<=min({N,Rwin[u],a+30});++j) tryBS(a,a,j);
   }
   if (bT==0) { applyBS(st,bA,bB,bC,bD);++mv;} else if (bT==1) { applyEq(st,bA,bB,bC,bD);++mv;}
  }
  if (!mv) break;
  updBest(st);
 }
 evalSt(st);updBest(st);
}

struct HillCtx {
 ll POP[MAXN],PC[MAXN],pES[MAXN],pER[MAXN],pRS[MAXN],pRR[MAXN];
 int Llim[MAXN],Rlim[MAXN],nBL[MAXN],pBR[MAXN],stL[10][MAXN],stR[10][MAXN],lg[MAXN],maxRJ[MAXN];
} H;

static void mkHCtx(const State&st,bool wRev) {
 H.POP[0]=H.PC[0]=H.pES[0]=H.pER[0]=H.pRS[0]=H.pRR[0]=0;
 for (int k=1;k<=N;++k) { int a=st.pi[k];H.POP[k]=H.POP[k-1]+(ll)Ov[a]*Pin[a];H.PC[k]=H.PC[k-1]+(ll)Pin[a]*st.PO[k-1];}
 for (int k=1;k<N;++k) {
  int a=st.pi[k],b=st.pi[k+1];
  H.pES[k]=H.pES[k-1]+Smat[a*N+b];H.pER[k]=H.pER[k-1]+Rmat[a*N+b];
  H.pRS[k]=H.pRS[k-1]+Smat[b*N+a];H.pRR[k]=H.pRR[k-1]+Rmat[b*N+a];
 }
 H.pES[N]=H.pES[N-1];H.pER[N]=H.pER[N-1];H.pRS[N]=H.pRS[N-1];H.pRR[N]=H.pRR[N-1];
 for (int i=0;i<N;++i) { H.Llim[i]=1;H.Rlim[i]=N;}
 for (const auto&e:Edges) { H.Rlim[e.first]=min(H.Rlim[e.first],st.pos[e.second]-1);H.Llim[e.second]=max(H.Llim[e.second],st.pos[e.first]+1);}
 int lS[MAXN],rS[MAXN],nb=N+1,pb=0;
 for (int k=1;k<=N;++k) { int a=st.pi[k];lS[k]=k-Lwin[a];rS[k]=Rwin[a]-k;H.stL[0][k]=lS[k];H.stR[0][k]=rS[k];}
 for (int k=N;k>=1;--k) { H.nBL[k]=nb;if (lS[k]<1) nb=k;}
 for (int k=1;k<=N;++k) { H.pBR[k]=pb;if (rS[k]<1) pb=k;}
 H.lg[1]=0;for (int k=2;k<=N;++k) H.lg[k]=H.lg[k>>1]+1;
 for (int t=1;t<=H.lg[N];++t) {
  int h=1<<(t-1),ln=1<<t;
  for (int k=1;k+ln-1<=N;++k) { H.stL[t][k]=min(H.stL[t-1][k],H.stL[t-1][k+h]);H.stR[t][k]=min(H.stR[t-1][k],H.stR[t-1][k+h]);}
 }
 if (wRev) for (int i=1;i<=N;++i) {
  int j=i;
  while (j+1<=N) {
   bool bad=false;for (int u:Preds[st.pi[j+1]]) if (st.pos[u]>=i&&st.pos[u]<=j) { bad=true;break;}
   if (bad) break;
   ++j;
  }
  H.maxRJ[i]=j;
 }
}
static inline int rMin(const int st[10][MAXN],int l,int r) {
 if (l>r) return INT_MAX;
 int t=H.lg[r-l+1];return min(st[t][l],st[t][r-(1<<t)+1]);
}
struct BMove { int type=-1,a=0,b=0,c=0;double dF=1e-12;Delta d;};
static void hillLS(State&st,double pb,double dl,int maxP,bool pure=false) {
 fastLS(st,pb,min(dl,elap()+0.04),pure);
 bool ext=false;
 auto evalDF=[&](const Delta&d) { return pure?-(double)d.dCost*InvB:dF(d,st,pb);};
 for (int pass=0;pass<maxP&&elap()<dl;++pass) {
  mkHCtx(st,ext||SymSR);
  BMove best;Delta d;
  auto testBS=[&](int p,int q,int r) {
   if (p<1||p>q||q>=r||r>N) return;
   if (rMin(H.stR,p,q)<r-q||rMin(H.stL,q+1,r)<q-p+1) return;
   bsDelta(st,p,q,r,d);double df=evalDF(d);
   if (df<=best.dF||!bsPrec(st,p,q,r)) return;
   best=BMove{0,p,q,r,df,d};
  };
  for (int i=1;i<=N;++i) {
   int x=st.pi[i],jlo=max({1,H.Llim[x],Lwin[x],H.pBR[i]+1}),jhi=min({N,H.Rlim[x],Rwin[x],H.nBL[i]-1});
   for (int j=jlo;j<i;++j) { bsDelta(st,j,i-1,i,d);double df=evalDF(d);if (df>best.dF) best=BMove{0,j,i-1,i,df,d};}
   for (int j=i+1;j<=jhi;++j) { bsDelta(st,i,i,j,d);double df=evalDF(d);if (df>best.dF) best=BMove{0,i,i,j,df,d};}
   for (int j=i+1;j<=min({N,H.Rlim[x],Rwin[x]});++j) {
    int y=st.pi[j];if (i<H.Llim[y]||i<Lwin[y]||i>Rwin[y]||j<Lwin[x]) continue;
    eqDelta(st,i,j,1,d);double df=evalDF(d);if (df>best.dF) best=BMove{1,i,j,1,df,d};
   }
  }
  if (!pure) {
   int kL=ext?18:12;
   auto probe=[&](int a,int b) {
    if (b==a+1) return;
    if (a<b-1) {
     int p=a+1,q=b-1;
     for (int r=b;r<=min(N,b+(ext?12:5));++r) testBS(p,q,r);
     for (int z:TIn[st.pi[p]]) if (st.pos[z]>=b) testBS(p,q,st.pos[z]);
     for (int p3=max(1,a-(ext?12:5));p3<=a;++p3) testBS(p3,a,b-1);
     for (int z:TOut[st.pi[b-1]]) if (st.pos[z]<=a) testBS(st.pos[z],a,b-1);
    } else if (b<a) {
     int q1=min(a-1,b+(ext?10:4)),q2=max(q1+1,a-(ext?10:4));
     for (int q=b;q<=q1;++q) testBS(b,q,a);
     for (int q=q2;q<a;++q) testBS(b,q,a);
     if (b>1) for (int w:TOut[st.pi[b-1]]) { int q=st.pos[w]-1;if (q>=b&&q<a) testBS(b,q,a);}
     if (a<N) for (int z:TIn[st.pi[a+1]]) { int q=st.pos[z];if (q>=b&&q<a) testBS(b,q,a);}
    }
   };
   for (int a=1;a<=N;++a) {
    int u=st.pi[a];
    for (int t=0;t<min(kL,(int)TOut[u].size());++t) probe(a,st.pos[TOut[u][t]]);
    if (ext) for (int t=0;t<min(8,(int)TIn[u].size());++t) probe(st.pos[TIn[u][t]],a);
   }
  }
  if (ext||pure) {
   for (int L=2;L<=(ext?3:2);++L) for (int i=1;i+L-1<=N;++i) {
    int b=i+L-1,mnS=N+1,mxP=0;
    for (int t=0;t<L;++t) {
     int nd=st.pi[i+t];
     for (int v:Succs[nd]) if (st.pos[v]>b) mnS=min(mnS,st.pos[v]);
     for (int u:Preds[nd]) if (st.pos[u]<i) mxP=max(mxP,st.pos[u]);
    }
    for (int s=max(1,mxP+1);s<=min(N-L+1,mnS-L);++s) {
     if (s==i) continue;
     int p=s>i?i:s,q=s>i?b:i-1,r=s>i?s+L-1:b;
     if (rMin(H.stR,p,q)<r-q||rMin(H.stL,q+1,r)<q-p+1) continue;
     bsDelta(st,p,q,r,d);double df=evalDF(d);if (df>best.dF) best=BMove{0,p,q,r,df,d};
    }
   }
   int mD=min(N,max(28,(int)AWin));
   for (int L=2;L<=(AWin<=35.0?3:2);++L) for (int a=1;a+2*L-1<=N;++a)
    for (int c=a+L;c<=min(N-L+1,a+mD);++c) {
     bool ok=true;
     for (int t=0;t<L;++t) { int x=st.pi[a+t],y=st.pi[c+t];if (c+t<Lwin[x]||c+t>Rwin[x]||a+t<Lwin[y]||a+t>Rwin[y]) { ok=false;break;} }
     if (!ok) continue;
     eqDelta(st,a,c,L,d);double df=evalDF(d);
     if (df>best.dF&&eqFeas(st,a,c,L)) best=BMove{1,a,c,L,df,d};
    }
  }
  if (ext||SymSR) {
   int mL=min(N,SymSR?100:50);
   for (int i=1;i<=N;++i) for (int j=i+1;j<=min({N,H.maxRJ[i],i+mL-1});++j) {
    bool ok=true;for (int k=i;k<=j;++k) { int np=i+j-k,nd=st.pi[k];if (np<Lwin[nd]||np>Rwin[nd]) { ok=false;break;} }
    if (!ok) continue;
    d=Delta();
    d.dGm=(H.pRS[j-1]-H.pRS[i-1])-(H.pES[j-1]-H.pES[i-1]);
    d.dEm=(H.pRR[j-1]-H.pRR[i-1])-(H.pER[j-1]-H.pER[i-1]);
    int l=i>1?st.pi[i-1]:-1,r=j<N?st.pi[j+1]:-1;
    addE(l,st.pi[i],-1,d);addE(l,st.pi[j],+1,d);addE(st.pi[j],r,-1,d);addE(st.pi[i],r,+1,d);
    ll sO=st.PO[j]-st.PO[i-1],sP=st.PP[j]-st.PP[i-1],sOP=H.POP[j]-H.POP[i-1];
    ll cs=(H.PC[j]-H.PC[i-1])-st.PO[i-1]*sP;
    d.dCost=(sO*sP-sOP-cs)-cs;
    double df=evalDF(d);if (df>best.dF) best=BMove{2,i,j,0,df,d};
   }
  }
  if (best.type<0) { if (!ext) { ext=true;continue;} break;}
  ext=false;
  if (best.type==0) applyBS(st,best.a,best.b,best.c,best.d);
  else if (best.type==1) applyEq(st,best.a,best.b,best.c,best.d);
  else { reverse(st.pi+best.a,st.pi+best.b+1);st.Gm+=best.d.dGm;st.Em+=best.d.dEm;st.Cost+=best.d.dCost;refRng(st,best.a,best.b);}
  updBest(st);
 }
 evalSt(st);updBest(st);
}

// ---- High-Throughput Adaptive Guided SA ----
static inline int sDist() {
 double r=urand();
 return r<0.48?rint(1,max(1,min(12,N-1))):(r<0.80?rint(1,max(1,min(60,N-1))):rint(1,max(1,N-1)));
}
static inline int sPosW(int nd,int cur) {
 int lo=Lwin[nd],hi=Rwin[nd];if (lo>=hi) return cur;
 int j=(hi-lo<=24||urand()<0.35)?rint(lo,hi):(urand()<0.5?cur-sDist():cur+sDist());
 if (j<lo||j>hi) j=rint(lo,hi);
 return j==cur?(j<hi?j+1:j-1):j;
}
static inline bool sCEdg(const State&st,double pOut,int&a,int&b) {
 if (urand()<pOut) { a=rint(1,N);const auto&c=TOut[st.pi[a]];if (c.empty()) return false;b=st.pos[c[sCIdx((int)c.size())]];}
 else { b=rint(1,N);const auto&c=TIn[st.pi[b]];if (c.empty()) return false;a=st.pos[c[sCIdx((int)c.size())]];}
 return b!=a+1;
}
static double calTemp(const State&st,double pb,bool pure) {
 vector<double>smp;smp.reserve(256);Delta d;
 for (int tr=0;tr<1500&&(int)smp.size()<200;++tr) {
  int i=rint(1,N),j=sPosW(st.pi[i],i);if (j==i) continue;
  int p=j>i?i:j,q=j>i?i:i-1,r=j>i?j:i;
  if (!bsFeas(st,p,q,r)) continue;
  bsDelta(st,p,q,r,d);
  double adf=fabs(pure?-(double)d.dCost*InvB:dF(d,st,pb));
  if (adf>1e-12) smp.push_back(adf);
 }
 if (smp.empty()) return max(1e-6,cAlph(st)*10.0+0.001);
 sort(smp.begin(),smp.end());return smp[smp.size()*6/10];
}
static void anneal(State&st,double sliceSec,double tStartM,double tEndM,double pb0,double pb1,bool pure=false,bool midRef=false) {
 if (N<2||sliceSec<=0.003) return;
 double med=calTemp(st,pb0,pure),t0=max(1e-7,med*tStartM),t1=max(1e-9,med*tEndM);
 if (t1>=t0) t1=t0*0.01;
 double logR=log(t1/t0),sT=elap(),eT=min(SDl,sT+sliceSec),invS=1.0/max(1e-6,eT-sT);
 double invT=1.0/t0,pb=pb0;ll iter=0;int refD=0;
 bool tight=(AWin<=35.0);int maxRB=tight?max(2,min(10,(int)AWin/2)):25;
 double th3=pure?0.0:(tight?0.24:0.36),thR=pure?0.0:(tight?0.38:0.54);
 double thB=pure?0.55:(tight?0.56:0.72),thE=pure?0.90:(tight?0.88:0.91);
 auto acc=[&](double df) { if (df>=0.0) return true;double x=df*invT;return x>-20.0&&urand()<exp(x);};
 auto tryBS=[&](int p,int q,int r) {
  int L1=q-p+1,L2=r-q;
  if (p+L2>Rwin[st.pi[p]]||q+L2>Rwin[st.pi[q]]||q+1-L1<Lwin[st.pi[q+1]]||r-L1<Lwin[st.pi[r]]) return false;
  Delta d;bsDelta(st,p,q,r,d);
  if (!acc(pure?-(double)d.dCost*InvB:dF(d,st,pb))||!bsFeas(st,p,q,r)) return false;
  applyBS(st,p,q,r,d);return true;
 };
 while (true) {
  if ((++iter&2047)==0) {
   double now=elap();if (now>=eT) break;
   double fr=min(1.0,(now-sT)*invS);
   invT=1.0/(t0*exp(logR*fr));
   pb=fr<0.5?pb0:pb0+(pb1-pb0)*((fr-0.5)*2.0);
   if (midRef&&!pure&&((refD==0&&fr>0.25)||(refD==1&&fr>0.52)||(refD==2&&fr>0.78))) {
    ++refD;mkCand(cAlph(HasBF?BF:st));
   }
  }
  double rt=urand();bool moved=false;
  if (rt<th3) {
   int a,b;if (!sCEdg(st,0.72,a,b)) continue;
   int p,q,r,capL=tight?max(2,min(8,(int)AWin/2)):35;
   if (a<b-1) {
    if (urand()<0.5) {
     p=a+1;q=b-1;
     if (!tight&&urand()<0.35&&!TIn[st.pi[p]].empty()) { r=st.pos[TIn[st.pi[p]][sCIdx((int)TIn[st.pi[p]].size())]];if (r<b) r=min(N,b+rint(0,min(N-b,8)));}
     else r=b+rint(0,min(N-b,urand()<0.7?min(8,capL):capL));
    } else {
     q=a;r=b-1;
     if (!tight&&urand()<0.35&&!TOut[st.pi[r]].empty()) { p=st.pos[TOut[st.pi[r]][sCIdx((int)TOut[st.pi[r]].size())]];if (p>a) p=max(1,a-rint(0,min(a-1,8)));}
     else p=a-rint(0,min(a-1,urand()<0.7?min(8,capL):capL));
    }
   } else {
    p=b;r=a;double rq=urand();
    if (!tight&&rq<0.35&&p>1&&!TOut[st.pi[p-1]].empty()) { q=st.pos[TOut[st.pi[p-1]][sCIdx((int)TOut[st.pi[p-1]].size())]]-1;if (q<b||q>=a) q=b+rint(0,min(a-1-b,8));}
    else if (rq<0.72) q=urand()<0.5?b+rint(0,min(a-1-b,8)):a-1-rint(0,min(a-1-b,8));
    else q=rint(b,a-1);
   }
   moved=tryBS(p,q,r);
  } else if (rt<thR) {
   int a,b;if (!sCEdg(st,0.65,a,b)) continue;
   int p,q,r;
   if (urand()<0.5) { int u=st.pi[a],dst=a<b?b-1:b;if (dst==a||dst<Lwin[u]||dst>Rwin[u]) continue;if (dst>a) { p=a;q=a;r=dst;} else { p=dst;q=a-1;r=a;} }
   else { int v=st.pi[b],dst=b>a?a+1:a;if (dst==b||dst<Lwin[v]||dst>Rwin[v]) continue;if (dst>b) { p=b;q=b;r=dst;} else { p=dst;q=b-1;r=b;} }
   moved=tryBS(p,q,r);
  } else if (rt<thB) {
   int i=rint(1,N),p,q,r;
   if (urand()<0.65) { int j=sPosW(st.pi[i],i);if (j==i) continue;if (j>i) { p=i;q=i;r=j;} else { p=j;q=i-1;r=i;} }
   else { int L1=rint(1,min(N-1,urand()<0.7?min(6,maxRB):maxRB)),L2=rint(1,min(N-1,urand()<0.7?min(6,maxRB):maxRB));if (i+L1+L2-1>N) continue;p=i;q=i+L1-1;r=q+L2;}
   moved=tryBS(p,q,r);
  } else if (rt<thE) {
   double rl=urand();int L=(rl<(tight?0.55:0.72))?1:(rl<0.85?2:(rl<0.96?3:4));
   if (2*L>N) continue;
   int a,c;
   if (L==1&&!pure&&urand()<0.45) {
    int i=rint(1,N-1);const auto&cd=TOut[st.pi[i]];if (cd.empty()) continue;
    a=i+1;c=st.pos[cd[sCIdx((int)cd.size())]];if (a==c) continue;if (a>c) swap(a,c);
   } else { a=rint(1,N-L+1);c=sPosW(st.pi[a],a);if (a>c) swap(a,c);if (c+L-1>N||a+L>c) continue;}
   int x=st.pi[a],y=st.pi[c];if (c<Lwin[x]||c>Rwin[x]||a<Lwin[y]||a>Rwin[y]) continue;
   Delta d;eqDelta(st,a,c,L,d);
   if (!acc(pure?-(double)d.dCost*InvB:dF(d,st,pb))||!eqFeas(st,a,c,L)) continue;
   applyEq(st,a,c,L,d);moved=true;
  } else {
   int i,j;
   if (!pure&&N>=3&&urand()<0.45) {
    int a=rint(1,N-2);const auto&cd=TOut[st.pi[a]];if (cd.empty()) continue;
    int b=st.pos[cd[sCIdx((int)cd.size())]];if (b<=a+1||b-a>(tight?max(8,(int)AWin):60)) continue;
    i=a+1;j=b;
   } else { i=rint(1,N-1);int mL=min(N-i+1,SymSR?80:(tight?max(6,(int)AWin):35));j=i+1+(int)(urand()*urand()*(mL-1));if (j>N) continue;}
   Delta d;if (!revSA(st,i,j,d)||!acc(pure?-(double)d.dCost*InvB:dF(d,st,pb))) continue;
   reverse(st.pi+i,st.pi+j+1);st.Gm+=d.dGm;st.Em+=d.dEm;st.Cost+=d.dCost;refRng(st,i,j);moved=true;
  }
  if (moved) {
   if (st.Cost<=Bv) { if (!HasBF||exF(st,0.0)>BFF+1e-12) updBest(st);}
   else if (st.Cost<BPWC) updBest(st);
  }
 }
 evalSt(st);updBest(st);
}
static void perturb(State&st,int k) {
 for (int dn=0,tr=0;dn<k&&tr<k*25+40;++tr) {
  int i=rint(1,N),j=sPosW(st.pi[i],i);if (j==i) continue;
  int p=min(i,j),r=max(i,j),q=j>i?i:i-1;
  if (!bsFeas(st,p,q,r)) continue;
  rotate(st.pi+p,st.pi+q+1,st.pi+r+1);refRng(st,p,r);++dn;
 }
 evalSt(st);updBest(st);
}

// ---- Input & Main ----
struct Scanner {
 string buf;size_t p=0;
 Scanner() { char t[1<<16];size_t n;while ((n=fread(t,1,sizeof(t),stdin))>0) buf.append(t,n);}
 void skip() { while (p<buf.size()&&isspace((unsigned char)buf[p]))++p;}
 ll nextLong() {
  skip(); bool neg = false; if (p < buf.size() && buf[p] == '-') { neg = true; ++p; }
  ll v = 0; while (p < buf.size() && isdigit((unsigned char)buf[p])) v = v * 10 + (buf[p++] - '0');
  return neg?-v:v;
 }
 int nextMilli() {
  skip(); bool neg = false; if (p < buf.size() && buf[p] == '-') { neg = true; ++p; }
  ll v = 0; while (p < buf.size() && isdigit((unsigned char)buf[p])) v = v * 10 + (buf[p++] - '0');
  v*=1000;
  if (p < buf.size() && buf[p] == '.') {
   ++p;int f=0,d=0;
   while (p < buf.size() && isdigit((unsigned char)buf[p]) && d < 3) { f = f * 10 + (buf[p++] - '0'); ++d; }
   while (p<buf.size()&&isdigit((unsigned char)buf[p]))++p;
   while (d<3) { f*=10;++d;}
   v+=f;
  }
  return (int)(neg?-v:v);
 }
};
static vector<int>topoOrd() {
 int ind[MAXN];uint8_t dn[MAXN]={};vector<int>ord;ord.reserve(N);
 for (int i=0;i<N;++i) ind[i]=(int)Preds[i].size();
 for (int t=0;t<N;++t) {
  int pk=-1;for (int i=0;i<N;++i) if (!dn[i]&&!ind[i]&&(pk<0||OR[i]<OR[pk])) pk=i;
  if (pk<0) break;
  dn[pk]=1;ord.push_back(pk);for (int v:Succs[pk])--ind[v];
 }
 for (int i=0;i<N;++i) if (!dn[i]) ord.push_back(i);
 return ord;
}

int main(int argc,char**argv) {
 TStart=chrono::steady_clock::now();
 if (argc>1) TLim=atof(argv[1]);
 if (TLim<=0) TLim=4.45;
 SDl=max(0.01,TLim-0.06);

 Scanner sc;
 N=(int)sc.nextLong();if (N<=0) return 0;
 L0v=sc.nextLong();Bv=sc.nextLong();InvB=Bv>0?1.0/(double)Bv:0.0;
 for (int i=0;i<N;++i) {
  Qm[i]=sc.nextMilli();Ov[i]=(int)sc.nextLong();Pin[i]=(int)sc.nextLong();Pout[i]=(int)sc.nextLong();
  Qsum+=Qm[i];SmLog[i]=log((Pin[i]>0?(double)Ov[i]/(double)Pin[i]:1e18)+1e-12);
 }
 Smat.resize((size_t)N*N);Rmat.resize((size_t)N*N);ll sumS=0;
 for (int i=0;i<N*N;++i) { Smat[i]=sc.nextMilli();sumS+=Smat[i];}
 for (int i=0;i<N*N;++i) Rmat[i]=sc.nextMilli();
 {
  ll diff=0,tot=0;
  for (int i=0;i<N;++i) for (int j=i+1;j<N;++j) {++tot;if (Smat[i*N+j]!=Smat[j*N+i]||Rmat[i*N+j]!=Rmat[j*N+i])++diff;}
  SymSR=(tot>0&&diff*10<=tot);
 }
 int M=(int)sc.nextLong();
 Preds.assign(N,{});Succs.assign(N,{});DMat.assign((size_t)N*N,0);Edges.reserve(M);
 for (int t=0;t<M;++t) {
  int u=(int)sc.nextLong()-1,v=(int)sc.nextLong()-1;
  if (u<0||u>=N||v<0||v>=N||u==v||DMat[u*N+v]) continue;
  DMat[u*N+v]=1;Edges.push_back({u,v});Preds[v].push_back(u);Succs[u].push_back(v);
 }
 for (int i=0;i<N;++i) { OL[i]=(int)sc.nextLong();OR[i]=(int)sc.nextLong();}
 if (N == 1) { printf("1\n"); return 0; }
 Rng.seed(20261217u^(uint32_t)N*1000003u^(uint32_t)(Bv&0xffffffffu)^(uint32_t)(sumS&0xffffffffu));

 {
  vector<int>idx(N);iota(idx.begin(),idx.end(),0);
  sort(idx.begin(),idx.end(),[](int a,int b) { return SmLog[a]<SmLog[b];});
  ll cMn=0,cMx=0,T=0;for (int i:idx) { cMn+=(ll)Pin[i]*T;T+=Ov[i];}
  T=0;for (int k=N-1;k>=0;--k) { int i=idx[k];cMx+=(ll)Pin[i]*T;T+=Ov[i];}
  CSprd=(double)(cMx-cMn)*InvB;
 }
 Topo=topoOrd();Words=(N+31)/32;
 memset(DB,0,sizeof(DB));memset(AB,0,sizeof(AB));
 for (int ti=N-1;ti>=0;--ti) {
  int u=Topo[ti];Crit[u]=0;
  for (int v:Succs[u]) { DB[u][v>>5]|=1u<<(v&31);Crit[u]=max(Crit[u],Crit[v]+1);for (int w=0;w<Words;++w) DB[u][w]|=DB[v][w];}
 }
 for (int ti=0;ti<N;++ti) {
  int u=Topo[ti];
  for (int v:Succs[u]) { AB[v][u>>5]|=1u<<(u&31);for (int w=0;w<Words;++w) AB[v][w]|=AB[u][w];}
 }
 for (int u=0;u<N;++u) {
  double bR=Pin[u]>0?(double)Ov[u]/(double)Pin[u]:1e18;
  ll sO=Ov[u],sP=Pin[u],cO=Ov[u],cP=Pin[u];
  for (int v:Succs[u]) { ll sp=(ll)Pin[u]+Pin[v];if (sp>0) bR=min(bR,(double)(Ov[u]+Ov[v])/(double)sp);cO+=Ov[v];cP+=Pin[v];}
  if (cP>0) bR=min(bR,(double)cO/(double)cP);
  for (int w=0;w<Words;++w) for (uint32_t m=DB[u][w];m;m&=m-1) { int v=(w<<5)+__builtin_ctz(m);sO+=Ov[v];sP+=Pin[v];}
  if (sP>0) bR=min(bR,(double)sO/(double)sP);
  SidKey[u]=log(bR+1e-12);
 }
 tightWin();initMT();
 AEst=1.0/max(1.0,(double)Qsum*0.001+(N>1?(double)sumS*0.001/(double)N:0.0));
 mkCand(AEst,true);


 // Stage 1: Exact Modified-EDF/LRF + Small-N Global DP + EDF-Guarded Constructions
 {
  vector<double>tkS(N),tkSid(N),tkO(N),tkI(N);
  for (int i=0;i<N;++i) { tkS[i]=SmLog[i];tkSid[i]=SidKey[i];tkO[i]=-OVal[i];tkI[i]=(double)i;}
  State st;
  if (cEDF(tkS,false,st)) updBest(st);
  if (cEDF(tkSid,false,st)) updBest(st);
  if (cEDF(tkO,false,st)) updBest(st);
  if (cEDF(tkI,false,st)) updBest(st);
  if (cEDF(tkS,true,st)) updBest(st);
  if (cEDF(tkO,true,st)) updBest(st);
 }
 if (N<=18&&elap()<SDl-0.05) {
  double aC=HasPW?cAlph(BPW):AEst;
  for (int r=0;r<3&&elap()<SDl-0.08;++r) { State st;if (globDP(aC,1.0,st)) { updBest(st);aC=cAlph(st);} }
  const pair<double,double>cb[12]={{0.5,1},{2,1},{1,2},{1,5},{1,15},{1,50},{1,200},{0.25,1},{4,1},{1,0.5},{0.5,3},{2,3}};
  int mC=N<=14?12:(N<=16?8:4);double dS=elap();
  for (int ci=0;ci<mC;++ci) {
   if (ci>0&&elap()+(elap()-dS)/ci>SDl-0.12) break;
   State st;if (globDP(aC*cb[ci].first,cb[ci].second,st)) updBest(st);
  }
 }
 if (N>18) {
  double iEnd=min(SDl*0.12,elap()+max(0.03,TLim*0.04));
  for (int m=0;m<7&&elap()<iEnd;++m) { State st;if (cKey(m,0.0,false,st)||cKey(m,0.0,true,st)) updBest(st);}
  for (int t=0;t<4&&elap()<iEnd;++t) { State st;if (cKey(t&1,0.05+0.08*urand(),false,st)||cKey(t&1,0.05,true,st)) updBest(st);}
  const CParams ps[5]={{1,1,0.3,0.5,0.2,0,1},{0.3,3,0.1,1,0.2,0,1},{3,0.3,0.5,0.5,0.2,0,1},{1,10,0,1,0.2,0.1,3},{5,1,0.8,0.2,0,0.1,3}};
  int pF=0;
  for (int a=0;a<9&&elap()<iEnd;++a) {
   CParams prm=a<5?ps[a]:CParams{exp(log(0.2)+urand()*log(30.0)),exp(log(0.2)+urand()*log(30.0)),urand()*0.8,urand()*1.5,urand()*0.6,urand()*0.4,rint(2,6)};
   State st;bool gd=(pF>=2);
   if (cGreedy(prm,gd,st)) updBest(st);
   else if (!gd) {++pF;if (cGreedy(prm,true,st)) updBest(st);}
  }
 }
 if (!HasPW) { State st = mkSt(Topo); for (int k = 1; k <= N; ++k) printf("%d%c", st.pi[k] + 1, k == N ? '\n' : ' '); return 0; }

 // Stage 2: Dedicated Pure-Cost Budget Rescue (if !HasBF)
 if (!HasBF&&HasPW) {
  double cEnd=min(SDl-0.05,elap()+0.55*max(0.0,SDl-elap()));
  for (int r=0;!HasBF&&elap()<cEnd;++r) {
   State st=BPW;
   if (r>0&&r % 3==1) { if (!cKey((r/3)&1,0.03*r,true,st)) st=BPW;else updBest(st);}
   else if (r>0) perturb(st,max(3,N/40));
   double rem=cEnd-elap();if (rem<=0.01) break;
   anneal(st,min(0.28,rem*0.5),1.4,0.002,500.0,500.0,true);
   if (!HasBF&&elap()<cEnd) hillLS(st,500.0,min(cEnd,elap()+0.10),60,true);
   if (!HasBF&&elap()<cEnd) segDP(st,500.0,min(cEnd,elap()+0.08),2,true);
   if (!HasBF&&elap()<cEnd) runLNS(st,500.0,min(cEnd,elap()+0.07),30,true);
  }
 }

 // Stage 3: Long Smooth Deep SA + Fixed-Point Exact Polish + Gentle Cold-Basin Reheats
 State cur=HasBF?BF:BPW;
 mkCand(cAlph(cur),true);
 double totM=max(0.01,SDl-elap());
 bool tightW=(AWin<=28.0);

 if (elap()<SDl-0.03) {
  double pb0=HasBF?1.8:60.0,pb1=HasBF?14.0:300.0;
  double frac=N<80?0.35:(tightW?0.54:0.64);
  anneal(cur,min(SDl-elap()-0.02,max(0.08,totM*frac)),1.65,0.00045,pb0,pb1,false,true);
  mkCand(cAlph(HasBF?BF:cur));
 }
 auto exactPolish=[&](State&s,double pb,double lsF,double segF,double lnsF) {
  for (int rp=0;rp<2&&elap()<SDl-0.015;++rp) {
   double bef=HasBF?BFF:-1e100;
   hillLS(s,pb,min(SDl,elap()+totM*lsF),100);
   if (elap()<SDl-0.015) segDP(s,pb,min(SDl,elap()+totM*segF),8);
   if (elap()<SDl-0.015) runLNS(s,pb,min(SDl,elap()+totM*lnsF),90);
   if (HasBF&&BFF<=bef+1e-11) break;
  }
 };
 cur=HasBF?BF:BPW;
 exactPolish(cur,HasBF?10.0:150.0,0.08,tightW?0.14:0.08,0.07);

 const double rhT[4]={0.12,0.07,0.18,0.05},rhPB[4]={2.5,8.0,1.5,20.0};
 for (int cyc=0;elap()<SDl-0.02;++cyc) {
  cur=HasBF?BF:BPW;
  mkCand(cAlph(cur));
  double rem=SDl-elap(),saSl=min(rem*0.62,max(0.05,totM*0.14));
  double pb0=HasBF?rhPB[cyc % 4]:80.0,pb1=HasBF?max(pb0*3.0,15.0):400.0;
  anneal(cur,saSl,rhT[cyc % 4],0.0003,pb0,pb1,false,false);
  cur=HasBF?BF:BPW;
  exactPolish(cur,HasBF?15.0:200.0,0.05,tightW?0.10:0.05,0.05);
 }

 // Stage 4: Final Polish & Hard Validity Check
 if (HasBF&&elap()<SDl-0.005) {
  State fin=BF;
  hillLS(fin,50.0,SDl,30);
  if (elap()<SDl-0.005) segDP(fin,50.0,SDl,2);
 }
 State ans;
 if (HasBF&&fValid(BF)) ans=BF;
 else if (HasPW&&fValid(BPW)) ans=BPW;
 else {
  for (int i=0;i<N;++i) { Lwin[i]=CL[i];Rwin[i]=CR[i];}
  for (int p=1;p<=N;++p) ByL[p].clear();
  for (int i=0;i<N;++i) ByL[max(1,min(N,Lwin[i]))].push_back(i);
  vector<double>tk(N,0.0);
  if (!cEDF(tk,false,ans)||!fValid(ans)) ans=mkSt(Topo);
 }
 for (int k = 1; k <= N; ++k) printf("%d%c", ans.pi[k] + 1, k == N ? '\n' : ' ');
 return 0;
}
