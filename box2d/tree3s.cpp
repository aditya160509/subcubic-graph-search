// TREE3: every clean bridgeless core exactly once. No early drops.
// Same method as tree2.cpp with DSTAR = 0. Differences: no drop code, twins are compared by their full canonical graph (no hash), and one acceptance test is made earlier.
// usage: tree3s S M 0 [NSPLIT PARTS PART [CUT2 PARTS2 PART2]]     every cell with m+D <= S, m <= M is exact
#include "nauty.h"
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <set>
#include <algorithm>
#include <ctime>
using namespace std; typedef unsigned long long U;
static const int NM=48; static int S,M,DS,nsplit=0,parts=1,part_=0; static double lim=1e18; static FILE*out=0; static bool stop_=false;
static U okT[NM][NM][NM]; // okT[k][l][t]: bit s set if a cycle with l points and t+s triangles is allowed, s = 0..k of them among the k new points
#define PC __builtin_popcountll
#define CT __builtin_ctzll
static bool bad(int l,int t){ if(l==3&&t==0)return true; for(int p=4;p<=64;p*=2)if(l+t<=p&&p<=l+2*t)return true; return false; }
struct G{ int n; U a[NM]; }; struct Ch{U m;int len,p,q;bool good;};
static long cell[NM][NM],nChild,nMax,nClean,nKey,nInv,nNau,splitc,splitd; static int n2=0,parts2=1,part2=0; // second split inside one part
static U hsh(U x){x*=0x9E3779B97F4A7C15ull;x^=x>>29;x*=0xBF58476D1CE4E5B9ull;x^=x>>32;return x;}
struct Nau{int lab[NM],orb[NM];bool triv;vector<U> cg;};
static void naut(const G&g,Nau&r){ nNau++; static DEFAULTOPTIONS_GRAPH(op); statsblk st; graph h[NM],cg[NM]; int ptn[NM]; op.getcanon=TRUE; op.defaultptn=FALSE;
  int k=0; for(int i=0;i<g.n;i++)if(PC(g.a[i])==3)r.lab[k++]=i; int d3=k; for(int i=0;i<g.n;i++)if(PC(g.a[i])==2)r.lab[k++]=i; for(int i=0;i<g.n;i++)ptn[i]=1; if(d3)ptn[d3-1]=0; ptn[g.n-1]=0;
  for(int i=0;i<g.n;i++){U w=0;for(U y=g.a[i];y;y&=y-1)w|=bit[CT(y)];h[i]=w;}
  densenauty(h,r.lab,ptn,r.orb,&op,&st,1,g.n,cg); r.triv=st.numorbits==g.n; r.cg.assign(cg,cg+g.n); }
static int low_[NM],num_[NM],tim; static bool anyB;
static void bdfs(const U*a,int v,int par){ num_[v]=low_[v]=++tim; for(U y=a[v];y&&!anyB;y&=y-1){int w=CT(y); if(w==par)continue; if(num_[w]){if(num_[w]<low_[v])low_[v]=num_[w];} else{bdfs(a,w,v);if(low_[w]<low_[v])low_[v]=low_[w];if(low_[w]>num_[v])anyB=true;}} }
static void without(const G&g,U away,G&h){ h=g; for(U y=away;y;y&=y-1){int v=CT(y);for(U z=g.a[v];z;z&=z-1)h.a[CT(z)]&=~(1ULL<<v);} for(U y=away;y;y&=y-1)h.a[CT(y)]=0; }
static bool bridgeless(const G&h){ memset(num_,0,sizeof(int)*h.n); tim=0;anyB=false; int s=0;while(!h.a[s])s++; bdfs(h.a,s,-1); return !anyB; }
static U deg2(const G&g){U t=0;for(int i=0;i<g.n;i++)if(PC(g.a[i])==2)t|=1ULL<<i;return t;}
static void chains(const G&g,vector<Ch>&c){ c.clear(); U two=deg2(g); for(U left=two;left;){int v=CT(left);U m=1ULL<<v;int e[2],i=0;for(U y=g.a[v];y;y&=y-1){int pr=v,w=CT(y);while((two>>w&1)&&w!=v){m|=1ULL<<w;U z=g.a[w]&~(1ULL<<pr);pr=w;w=CT(z);}e[i++]=w;} left&=~m; c.push_back({m,PC(m),e[0],e[1],false});} }
static bool isGood(const G&g,U m){ G h; without(g,m,h); return bridgeless(h); }
static int longestAll(const G&g,U away){ G h; without(g,away,h); static vector<Ch> c; c.clear(); U two=deg2(h); int best=0; for(U left=two;left;){int v=CT(left);U m=1ULL<<v;for(U y=h.a[v];y;y&=y-1){int pr=v,w=CT(y);while((two>>w&1)&&w!=v){m|=1ULL<<w;U z=h.a[w]&~(1ULL<<pr);pr=w;w=CT(z);}} left&=~m;best=max(best,PC(m));} return best; }
static U inv(const G&g,U seed,U two){ U h=0,seen=seed,cur=seed;int d=0; while(cur){U nx=0;int e=0;for(U y=cur;y;y&=y-1){int v=CT(y);nx|=g.a[v];e+=PC(g.a[v]&cur);} h=hsh(h^(U)(d*1000003+PC(cur)*10007+e*101+PC(cur&two)));cur=nx&~seen;seen|=cur;d++;} return h; }
// all simple paths from p to the marks in 'want', stored by length; only starts with at least one wanted end are run
struct Path{const U*a;U want;vector<pair<int,U>>*base;int idx[NM]; void go(int v,U m,int l){U y=a[v]&~m; while(y){int w=CT(y);y&=y-1;U m2=m|1ULL<<w;if(want>>w&1)base[idx[w]].push_back({l+1,m2});if(a[w]&~m2)go(w,m2,l+1);}}
  void shortp(int v,U m,int l,int L){U y=a[v]&~m; while(y){int w=CT(y);y&=y-1;U m2=m|1ULL<<w;if(want>>w&1)base[idx[w]].push_back({l+1,m2});if(l+1<L)shortp(w,m2,l+1,L);}} };
static void subsets(vector<U>&V,U mu,int n0,int k,U sset){ if(k>24){fprintf(stderr,"k too big\n");exit(3);} for(U x=0;x<(1ULL<<k);x++)if(sset>>PC(x)&1)V.push_back(mu|x<<n0); }
static void visit(const G&g,int D){ cell[g.n][D]++; if(out&&(!DS||(g.n==S-DS&&D==DS))){for(int i=0;i<g.n;i++)for(U y=g.a[i]>>i>>1<<i<<1;y;y&=y-1)fprintf(out,"%d-%d ",i,CT(y));fputc('\n',out);} }
static void grow(const G&g,vector<U>&V,const vector<Ch>&pc,const Nau*pn){ int n=g.n; U two=deg2(g); int D=PC(two); if(stop_)return; if((double)clock()/CLOCKS_PER_SEC>lim){stop_=true;return;}
  int kmax=min(M-n,(S-n-D)/2+1); if(kmax<1)return; int o[NM],d=0; for(U y=two;y;y&=y-1)o[d++]=CT(y);
  Nau self; bool triv; if(pn)triv=pn->triv; else{naut(g,self);triv=self.triv;}
  int Kall=0;for(auto&x:pc)Kall=max(Kall,x.len); int chOf[NM]; for(size_t i=0;i<pc.size();i++)for(U y=pc[i].m;y;y&=y-1)chOf[CT(y)]=i;
  bool skipk[NM]; for(int k=1;k<=kmax;k++)skipk[k]=D+k-2<1;
  // k = 1 and all chains of the parent have one point: the child is refused if a good single mark u that is not a foot shares a neighbour with another single mark w that is not a foot
  // (u stays good, and h-u then has a chain of two points, more than the new mark offers). So the two feet must meet all these pairs.
  vector<pair<int,int>> cf; if(Kall<=1){ U good1=0;for(auto&x:pc)if(x.good)good1|=x.m; for(int p=0;p<n;p++)if(PC(g.a[p])==3){U z=g.a[p]&two;if(PC(z)<2)continue;for(U y=z;y;y&=y-1)for(U x=y&(y-1);x;x&=x-1)if((good1>>CT(y)|good1>>CT(x))&1)cf.push_back({CT(y),CT(x)});} if(cf.size()>8)skipk[1]=true; /* a foot lies in at most 4 pairs */ }
  bool any=false;for(int k=1;k<=kmax;k++)any|=!skipk[k]; if(!any)return; auto feetOK=[&](int p,int q){for(auto&x:cf)if(x.first!=p&&x.first!=q&&x.second!=p&&x.second!=q)return false;return true;};
  static vector<pair<int,U>> store[NM][NM*NM/4]; static int depth=0; vector<pair<int,U>>*pt=store[depth++]; for(int i=0;i<d*d;i++)pt[i].clear();
  // first the paths with at most SH points: which pairs can still work for some k and some marking?
  int rst[NM][NM]; { U chg[NM]; int m1=0,c1=-1,m2=0,c2=-1,m3=0; for(size_t z=0;z<pc.size();z++)if(pc[z].good){int l=pc[z].len;if(l>m1){m3=m2;m2=m1;c2=c1;m1=l;c1=z;}else if(l>m2){m3=m2;m2=l;c2=z;}else if(l>m3)m3=l;}
    for(int i=0;i<d;i++)for(int j=i+1;j<d;j++){int a=chOf[o[i]],b=chOf[o[j]];rst[i][j]=(c1!=a&&c1!=b)?m1:(c2!=a&&c2!=b)?m2:m3;} (void)chg; }
  { const int SH=7; Path ph;ph.a=g.a;ph.base=0;for(int i=0;i<d;i++)ph.idx[o[i]]=i; U alive[NM]={0};
    for(int i=0;i<d;i++){ph.want=0;for(int j=i+1;j<d;j++){bool any=false;for(int k=max(1,rst[i][j]);k<=kmax&&!any;k++)any=!skipk[k]&&(k>1||feetOK(o[i],o[j]));if(any)ph.want|=1ULL<<o[j];} if(!ph.want)continue; ph.base=&pt[i*d];ph.shortp(o[i],1ULL<<o[i],1,SH);
      for(int j=i+1;j<d;j++)if(ph.want>>o[j]&1){auto&pl=pt[i*d+j];bool live=pl.empty();for(int k=max(1,rst[i][j]);k<=kmax&&!live;k++){if(skipk[k]||(k==1&&!feetOK(o[i],o[j])))continue;const U full=(1ULL<<(k+1))-1;for(U mu:V){U s=full;for(auto&x:pl){s&=okT[k][x.first+k][PC(mu&x.second)];if(!s)break;}if(s){live=true;break;}}} if(live){alive[i]|=1ULL<<j;alive[j]|=1ULL<<i;} pl.clear();} }
    // full lists, started from as few points as possible
    U todo=0;for(int i=0;i<d;i++)if(alive[i])todo|=1ULL<<i; while(true){int b=-1,bd=0;for(U y=todo;y;y&=y-1){int i=CT(y);int e=PC(alive[i]);if(e>bd){bd=e;b=i;}} if(b<0)break; ph.want=0;for(U y=alive[b];y;y&=y-1)ph.want|=1ULL<<o[CT(y)]; vector<pair<int,U>>*sv=ph.base; static vector<pair<int,U>> tmp[NM]; for(U y=alive[b];y;y&=y-1)tmp[CT(y)].clear(); ph.base=tmp; ph.go(o[b],1ULL<<o[b],1); ph.base=sv;
      for(U y=alive[b];y;y&=y-1){int j=CT(y);pt[min(b,j)*d+max(b,j)].swap(tmp[j]);alive[j]&=~(1ULL<<b);} alive[b]=0; } }
  std::set<vector<U>> sib; vector<Ch> cc;
  for(int i=0;i<d&&!stop_;i++)for(int j=i+1;j<d&&!stop_;j++){ auto&pl=pt[i*d+j]; if(pl.empty())continue; int p=o[i],q=o[j]; bool sorted_=false; int rest=rst[i][j];
    for(int k=max(1,rest);k<=kmax;k++){ if(skipk[k]||(k==1&&!feetOK(p,q)))continue; int D2=D+k-2; nChild++; if(!sorted_){sort(pl.begin(),pl.end(),[](const pair<int,U>&x,const pair<int,U>&y){return x.first<y.first;});sorted_=true;}
      const U full=(1ULL<<(k+1))-1; size_t first=0; for(;first<V.size();first++){U s=full,mu=V[first];for(auto&x:pl){s&=okT[k][x.first+k][PC(mu&x.second)];if(!s)break;}if(s)break;} if(first==V.size())continue;
      G h=g;h.n=n+k;int pr=p;for(int z=0;z<k;z++){int w=n+z;h.a[w]=1ULL<<pr;h.a[pr]|=1ULL<<w;pr=w;}h.a[pr]|=1ULL<<q;h.a[q]|=1ULL<<pr; U nw=((1ULL<<k)-1)<<n; nClean++;
      chains(h,cc); bool okk=true; vector<U> cand; for(auto&x:cc){ if(x.m==nw){x.good=true;continue;} x.good=isGood(h,x.m); if(x.good){if(x.len>k){okk=false;break;}if(x.len==k)cand.push_back(x.m);} } if(!okk){nMax++;continue;}
      // canonical last step: longest good chain; then the largest value of longestAll; then inv; then nauty
      Nau r;bool used=false; if(!cand.empty()){ vector<U> c2; for(U m:cand){int l=longestAll(h,m);if(l>Kall){okk=false;break;}if(l==Kall)c2.push_back(m);} if(!okk){nKey++;continue;} if(!c2.empty()){U tw=deg2(h),best=inv(h,nw,tw),ties=nw;int nt=1;for(U m:c2){U v=inv(h,m,tw);if(v>best){okk=false;break;}if(v==best){ties|=m;nt++;}} if(!okk){nInv++;continue;} if(nt>1){naut(h,r);used=true;int v=-1;for(int z=0;z<h.n;z++)if(ties>>r.lab[z]&1){v=r.lab[z];break;} okk=false;for(U y=nw;y;y&=y-1)okk|=r.orb[CT(y)]==r.orb[v];if(!okk)continue;}} }
      if(!triv){if(!used){naut(h,r);used=true;}if(!sib.insert(r.cg).second)continue;}
      if(nsplit&&n<nsplit&&h.n>=nsplit&&(splitc++)%parts!=part_)continue; if(n2&&n<n2&&h.n>=n2&&(splitd++)%parts2!=part2)continue; if(!(nsplit&&h.n<nsplit&&part_!=0)&&!(n2&&h.n<n2&&part2!=0))visit(h,D2);
      if(h.n>=M||h.n+D2>S)continue; vector<U> W; for(size_t z=first;z<V.size();z++){U s=full,mu=V[z];for(auto&x:pl){s&=okT[k][x.first+k][PC(mu&x.second)];if(!s)break;}if(s)subsets(W,mu,n,k,s);} grow(h,W,cc,used?&r:0); if(stop_)break; } }
  depth--; }
int main(int c,char**v){ S=atoi(v[1]);M=atoi(v[2]);DS=atoi(v[3]);if(M>=NM){puts("M too big");return 3;}if(c>6){nsplit=atoi(v[4]);parts=atoi(v[5]);part_=atoi(v[6]);}if(c>9){n2=atoi(v[7]);parts2=atoi(v[8]);part2=atoi(v[9]);if(n2<=nsplit){puts("second cut must be deeper");return 3;}}
  for(int k=0;k<NM;k++)for(int l=0;l<NM;l++)for(int t=0;t<NM;t++){U m=0;for(int s=0;s<=k&&t+s<=l;s++)if(!bad(l,t+s))m|=1ULL<<s;okT[k][l][t]=m;}
  for(int n=3;n<=M&&2*n<=S;n++){ G g;g.n=n;memset(g.a,0,sizeof g.a);for(int i=0;i<n;i++){int j=(i+1)%n;g.a[i]|=1ULL<<j;g.a[j]|=1ULL<<i;} U cs=0;for(int t=0;t<=n;t++)if(!bad(n,t))cs|=1ULL<<t; if(!cs)continue; if(nsplit&&n>=nsplit&&(splitc++)%parts!=part_)continue; if(n2&&n>=n2&&(splitd++)%parts2!=part2)continue; if(!(nsplit&&n<nsplit&&part_!=0)&&!(n2&&n<n2&&part2!=0))cell[n][n]++; if(2*n+0>S)continue; vector<U> V;subsets(V,0,0,n,cs);vector<Ch> cc; cc.push_back({(1ULL<<n)-1,n,0,0,false}); grow(g,V,cc,0); }
  for(int n=3;n<=M;n++)for(int D=n;D>=1;D--)if(cell[n][D])printf("m=%d D=%d clean=%ld\n",n,D,cell[n][D]);
  printf("%s S=%d M=%d target D=%d split %d %d/%d sub %d %d/%d | children %ld, clean %ld, longer chain %ld, key %ld, inv %ld, nauty %ld, cpu %.1f\n",stop_?"TIME LIMIT, NOT COMPLETE":"COMPLETE",S,M,DS,nsplit,part_,parts,n2,part2,parts2,nChild,nClean,nMax,nKey,nInv,nNau,(double)clock()/CLOCKS_PER_SEC);return stop_?2:0;}
