// Exhaustive generator: connected graphs, min degree 2, max degree exactly DEL, sum(3-deg)+ = at most P,
// hubs (deg>=4) pairwise nonadjacent, no C4,C8,C16, order<=N.  Level = number of closed vertices.
// Completeness: any target H extends the state; next vertex may be chosen by any rule; dedupe is by isomorphism of (graph,closed set).
#include <bits/stdc++.h>
extern "C" {
#include "nauty.h"
}
using namespace std; typedef uint32_t u32; typedef unsigned __int128 u128; typedef uint64_t u64;
int N,DEL,P,MODE=0;
struct S{int n; u32 cl; u32 a[32];};
#define DEG(s,v) __builtin_popcount((s).a[v])
static u32 Pm[33]; // Pm[L] = endpoints of simple paths of length L from src
static const u32 *AA; 
static void dfs(int v,u32 vis,int L,int maxL){
  u32 nb=AA[v]&~vis; L++; Pm[L]|=nb; if(L>=maxL) return;
  while(nb){int w=__builtin_ctz(nb); nb&=nb-1; if((AA[w]&~vis)&~(1u<<w)) dfs(w,vis|(1u<<w),L,maxL);}
}
static void paths(const u32*a,int src,u32 avoid,int maxL){AA=a; memset(Pm,0,sizeof Pm); dfs(src,avoid|(1u<<src),0,maxL);}
static u128 canon(const S&s,S&out){
  static DEFAULTOPTIONS_GRAPH(op); static statsblk st; graph g[32],cg[32]; int lab[32],ptn[32],orb[32];
  op.getcanon=TRUE; op.defaultptn=FALSE; int n=s.n,k=0;
  for(int i=0;i<n;i++) if(s.cl>>i&1) lab[k++]=i; int c=k; for(int i=0;i<n;i++) if(!(s.cl>>i&1)) lab[k++]=i;
  for(int i=0;i<n;i++) ptn[i]=1; if(c) ptn[c-1]=0; ptn[n-1]=0;
  for(int i=0;i<n;i++){g[i]=0; for(u32 x=s.a[i];x;x&=x-1) g[i]|=bit[__builtin_ctz(x)];}
  densenauty(g,lab,ptn,orb,&op,&st,1,n,cg);
  out.n=n; out.cl=(c==32)?~0u:((1u<<c)-1); u64 h1=n*1000003ull+c,h2=c*7919ull+n*31;
  for(int i=0;i<n;i++){u32 r=0; for(setword x=cg[i];x;){int j=FIRSTBITNZ(x); x&=~bit[j]; r|=1u<<j;} out.a[i]=r;
    h1=(h1^r)*0x9E3779B97F4A7C15ull; h1^=h1>>29; h2=(h2+r)*0xC2B2AE3D27D4EB4Full; h2^=h2>>31;}
  return ((u128)h1<<64)|h2;
}
struct H{size_t operator()(u128 x)const{return (size_t)(x>>64)^(size_t)x;}};
struct Level{vector<u32> buf; vector<u64> off; unordered_set<u128,H> seen;
  void add(const S&s){S c; u128 h=canon(s,c); if(!seen.insert(h).second) return; off.push_back(buf.size()); buf.push_back(c.n); buf.push_back(c.cl); for(int i=0;i<c.n;i++) buf.push_back(c.a[i]);}
  S get(size_t i){S s; u64 o=off[i]; s.n=buf[o]; s.cl=buf[o+1]; memset(s.a,0,sizeof s.a); for(int j=0;j<s.n;j++) s.a[j]=buf[o+2+j]; return s;}};
Level *nxt; u64 outc=0,dead=0;
static u32 comp[32]; int LBR=0; 
static inline u32 hubsOf(const S&s){u32 h=0; for(int i=0;i<s.n;i++) if(DEG(s,i)>=4) h|=1u<<i; return h;}
static int portsUsed(const S&s){int p=0; for(int i=0;i<s.n;i++) if(s.cl>>i&1){int d=DEG(s,i); if(d<3)p+=3-d;} return p;}
static u32 badpair[32]; static bool havebad[32];
static S cur; static int V; static vector<S> *dummy;
static u32 badP(int w){ if(!havebad[w]){havebad[w]=true; paths(cur.a,w,1u<<V,14); badpair[w]=Pm[2]|Pm[6]|Pm[14];} return badpair[w];}
static vector<u128> tab,tab0; static u64 tmask; int SPL=0,PJ=0,PK=1; u64 nodes=0,cut=0; int LOC=0; static void rec(const S&s);
static bool locbad(const S&s){ if(!LOC) return false; u32 hb=hubsOf(s); 
  for(u32 x=s.cl;x;x&=x-1){int v=__builtin_ctz(x); int d=DEG(s,v); if(d==2){ if(s.a[v]&hb) return true; for(u32 y=s.a[v]&s.cl;y;y&=y-1) if(DEG(s,__builtin_ctz(y))==2) return true;}
    if(d==3){ if(__builtin_popcount(s.a[v]&hb)==3) return true;
      if(__builtin_popcount(s.a[v]&hb)==2){int w=__builtin_ctz(s.a[v]&~hb); if((s.cl>>w&1)&&DEG(s,w)==3&&__builtin_popcount(s.a[w]&hb)==2){ // two cubic, all outside at hubs; safe unless a closed hub of degree 4 is hit twice
          u32 c=s.a[v]&s.a[w]&hb; if(!c) return true; } } } }
  return false;}
static void emit(const S&s){
  if((s.cl|0)==((s.n==32)?~0u:((1u<<s.n)-1))){ if(locbad(s)) return; outc++; printf("HIT %d",s.n); for(int i=0;i<s.n;i++) printf(" %u",s.a[i]); printf("\n"); return;}
  if(locbad(s)){cut++;return;} S c; u128 h=canon(s,c); bool pre=SPL&&__builtin_popcount(s.cl)<=SPL; vector<u128>&TT=pre?tab0:tab; u64 i=(u64)h&(pre?((1ull<<20)-1):tmask); if(TT[i]==h) return; if(pre) TT[i]=h; 
  // recursion uses globals: save them
  S sc=cur; int sV=V; u32 sb[32]; bool sh[32]; memcpy(sb,badpair,sizeof sb); memcpy(sh,havebad,sizeof sh);
  rec(c); if(!pre) tab[i]=h; cur=sc; V=sV; memcpy(badpair,sb,sizeof sb); memcpy(havebad,sh,sizeof sh);
}
static void finish(u32 chosen,int nnew,int e){
  S t=cur; if(t.n+nnew>N) return;
  for(u32 x=chosen;x;x&=x-1){int w=__builtin_ctz(x); t.a[w]|=1u<<V; t.a[V]|=1u<<w;}
  for(int i=0;i<nnew;i++){int w=t.n++; t.a[w]=1u<<V; t.a[V]|=1u<<w;}
  t.cl|=1u<<V;
  u32 hb=hubsOf(t); for(u32 x=hb;x;x&=x-1) if(t.a[__builtin_ctz(x)]&hb) return;
  emit(t);
}
static void choose(u32 cand,u32 chosen,int need,int R,int e){
  // need edges remaining; may use new vertices
  if(need<=R) finish(chosen,need,e);
  if(need==0) return;
  while(cand){int w=__builtin_ctz(cand); cand&=cand-1; choose(cand&~badP(w),chosen|(1u<<w),need-1,R,e);}
}
static void expand(const S s){
  int n=s.n,R=N-n; u32 all=(n==32)?~0u:((1u<<n)-1),op=all&~s.cl; u32 hb=hubsOf(s); int left=P-portsUsed(s); if(left<0) return;
  u32 capfull=0; int cap[32]; for(int i=0;i<n;i++){cap[i]=(s.a[i]&hb)?3:DEL; if(DEG(s,i)>=cap[i]) capfull|=1u<<i;}
  int best=-1; double bs=1e18; int forced=0; int need3=0;
  for(u32 x=op;x;x&=x-1){int u=__builtin_ctz(x); int d=DEG(s,u); u32 c=0;
    if(!(capfull>>u&1)){paths(s.a,u,0,15); c=op&~capfull&~(1u<<u)&~s.a[u]&~(Pm[3]|Pm[7]|Pm[15]);}
    comp[u]=c; int k=__builtin_popcount(c); int md=d+k+R; if(md<2){dead++;return;} if(md<3) forced++;
    // branching estimate
    double est; int nd=max(0,3-d); est=1; double b=1; for(int i=1;i<=nd;i++){b*=double(k-i+1>0?k-i+1:0)/i; est+=b;}
    if(cap[u]>3) {est=est*3+k*k+5;} est-=0.01*d;
    if(MODE==0){} else { // compact growth: bfs weights
      u32 b1=s.a[u],b2=0,b3=0,b4=0; for(u32 y=b1;y;y&=y-1) b2|=s.a[__builtin_ctz(y)]; for(u32 y=b2;y;y&=y-1) b3|=s.a[__builtin_ctz(y)]; for(u32 y=b3;y;y&=y-1) b4|=s.a[__builtin_ctz(y)];
      double w=__builtin_popcount(b2|b1)*4+__builtin_popcount(b1|b2|b3)*2+__builtin_popcount(b1|b2|b3|b4);
      if(MODE==1) est=-w-6*d; else if(MODE==2) est=est*4-w; else if(MODE==3) est=-(double)__builtin_popcount(b1|b2|b3|b4|(1u<<u));
      else { u32 rt=0; for(int i=0;i<n;i++) if((s.cl>>i&1)&&DEG(s,i)==DEL) rt|=1u<<i; int ds=(b1&rt)?1:(b2&rt)?2:(b3&rt)?3:(b4&rt)?4:5; 
        if(MODE==4) est=ds*1000+est; else if(MODE==5) est=ds*1000-w-6*d; else est=ds*3-w*0.5-3*d+est*0.3; }
    }
    if(est<bs){bs=est;best=u;}
  }
  if(R<=LBR){ // packing lower bound on new vertices
    int cu[32],cn=0; for(u32 x=op;x;x&=x-1){int u=__builtin_ctz(x); cu[cn++]=u;}
    int nd[32]; for(int i=0;i<cn;i++){int u=cu[i]; nd[i]=3-DEG(s,u)-__builtin_popcount(comp[u]);}
    // sharp internal bound: if need remains and pairs in comp conflict handled only by count
    u32 used=0,block=0; int tot=0; 
    vector<int> idx; for(int i=0;i<cn;i++) if(nd[i]>0) idx.push_back(i);
    sort(idx.begin(),idx.end(),[&](int a,int b){return nd[a]>nd[b];});
    for(int i:idx){int u=cu[i]; if(block>>u&1) continue; // u conflicts-shareable with chosen?
      // shareable with w iff no path of length 2,6,14
      paths(s.a,u,0,14); u32 ns=Pm[2]|Pm[6]|Pm[14]; if((used&~ns)) continue; used|=1u<<u; tot+=nd[i];}
    if(tot-left>R){dead++;return;}
  }
  if(forced>left){dead++;return;}
  V=best; cur=s; memset(havebad,0,sizeof havebad); int d=DEG(s,V); u32 c=comp[V];
  for(int e=max(2,d);e<=cap[V];e++){
    if(e==2&&left<1) continue;
    u32 cc=c;
    if(e>=4){ if(s.a[V]&hb) break; // neighbours must stay <=3
      u32 b=0; for(u32 x=cc;x;x&=x-1){int w=__builtin_ctz(x); if(DEG(s,w)>=3) b|=1u<<w;} cc&=~b;}
    choose(cc,0,e-d,R,e);
  }
}
u64 leafc=0; 
static void rec(const S&s){ nodes++; int k=__builtin_popcount(s.cl); if(SPL&&k==SPL){ if((leafc++)%PK!=(u64)PJ) return; }
  if((nodes&0xFFFFF)==0){fprintf(stderr,"N%d D%d P%d nodes %lluM hits %llu dead %lluM split %llu\n",N,DEL,P,(unsigned long long)(nodes>>20),(unsigned long long)outc,(unsigned long long)(dead>>20),(unsigned long long)leafc);}
  expand(s);}
int main(int c,char**v){N=atoi(v[1]);DEL=atoi(v[2]);P=atoi(v[3]);LOC=atoi(v[4]);int bits=atoi(v[5]); MODE=1;LBR=14; if(getenv("MODE"))MODE=atoi(getenv("MODE")); if(getenv("LBR"))LBR=atoi(getenv("LBR"));
  tab.assign(1ull<<bits,0); if(getenv("SPL")){SPL=atoi(getenv("SPL"));PJ=atoi(getenv("PJ"));PK=atoi(getenv("PK"));tab0.assign(1<<20,0);} tmask=(1ull<<bits)-1; setvbuf(stdout,0,_IOLBF,0);
  S s; memset(&s,0,sizeof s); s.n=DEL+1; if(s.n>N) return 0; for(int i=1;i<=DEL;i++){s.a[0]|=1u<<i; s.a[i]=1;} s.cl=1; rec(s);
  printf("COMPLETE split %d/%d@%d leaves %llu N%d D%d P%d LOC%d hits %llu nodes %llu dead %llu cut %llu\n",PJ,PK,SPL,(unsigned long long)leafc,N,DEL,P,LOC,(unsigned long long)outc,(unsigned long long)nodes,(unsigned long long)dead,(unsigned long long)cut);}
