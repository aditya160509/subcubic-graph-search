// LISTS: second program. Shares no code with tree2.cpp, diag.cpp, prune.cpp and does not use nauty.
// Breadth first: every list of clean bridgeless cores (m,D) with m+D <= S is stored; step E from every stored core; own isomorphism hash; every candidate is tested from scratch on all its cycles; no early drops.
// g++ -O3 -march=native -std=c++17 -pthread lists.cpp -o lists ;  usage: lists S M THREADS [SECONDS]
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <map>
#include <unordered_set>
#include <algorithm>
#include <thread>
#include <mutex>
#include <atomic>
#include <chrono>
using namespace std; typedef uint64_t u64; typedef unsigned __int128 u128;
struct Core{ uint8_t n; int8_t e[36][3]; };                         // neighbours, -1 = none
struct Key{u64 a,b;bool operator==(const Key&o)const{return a==o.a&&b==o.b;}}; struct KH{size_t operator()(const Key&k)const{return k.a;}};
static inline u64 mix(u64 x){x+=0x9e3779b97f4a7c15ull;x=(x^(x>>30))*0xbf58476d1ce4e5b9ull;x=(x^(x>>27))*0x94d049bb133111ebull;return x^(x>>31);}
// ---- isomorphism: colour refinement with hashes, then individualise one point of the first repeated colour, smallest certificate ----
static int refine(const Core&c,u64*col){ int n=c.n,cls=0; u64 nw[36],so[36]; for(;;){ for(int i=0;i<n;i++){u64 s=0;for(int k=0;k<3;k++)if(c.e[i][k]>=0)s+=mix(col[c.e[i][k]]^0x5851f42d4c957f2dull);nw[i]=mix(col[i]*3+s);} memcpy(col,nw,8*n);memcpy(so,col,8*n);sort(so,so+n);int k=unique(so,so+n)-so;if(k==cls)return k;cls=k;} }
static u128 certificate(const Core&c,const u64*start){ int n=c.n;u64 col[36];memcpy(col,start,8*n);int k=refine(c,col);
  if(k==n){u64 x=0,y=0;for(int i=0;i<n;i++){x+=mix(col[i]);for(int z=0;z<3;z++){int w=c.e[i][z];if(w>i){u64 p=min(col[i],col[w]),q=max(col[i],col[w]);x+=mix(p*0x2545F4914F6CDD1Dull+mix(q));y+=mix(mix(p^0xabcdefull)+q*0x9E3779B97F4A7C15ull);}}}return (u128)x<<64|y;}
  u64 so[36];memcpy(so,col,8*n);sort(so,so+n);u64 rep=0;for(int i=1;i<n;i++)if(so[i]==so[i-1]){rep=so[i];break;} u128 best=~(u128)0;for(int i=0;i<n;i++)if(col[i]==rep){u64 c2[36];memcpy(c2,col,8*n);c2[i]=mix(col[i]+12345);best=min(best,certificate(c,c2));} return best; }
static Key ident(const Core&c){ u64 col[36];for(int i=0;i<c.n;i++)col[i]=1+(c.e[i][2]>=0);u128 z=certificate(c,col);return{(u64)(z>>64)^mix(c.n),(u64)z}; }
// ---- clean test: all cycles, then search with forced points ----
struct Test{ vector<pair<u64,int>> cy; int top;
  static bool allowed(int l,int t){ for(int L=l+t;L<=l+2*t;L++)if(L==4||L==8||L==16||L==32||L==64)return false; return !(l==3&&t==0); }
  void walk(const Core&c,int root,int v,u64 seen,int len){ for(int k=0;k<3;k++){int w=c.e[v][k];if(w<0)continue;if(w==root&&len>2)cy.push_back({seen,len});
      else if(w>root&&len<top&&!(seen>>w&1))walk(c,root,w,seen|1ull<<w,len+1);} }
  // kind[l][a][f]: a forced triangles, f free points. 0 impossible, 1 all free points must be triangles, 2 none may be, 3 no condition left, 4 open
  unsigned char kind[40][41][41];
  bool solve(u64 T,u64 N){ int bf;u64 pick; for(bool ch=true;ch;){ch=false;bf=99;pick=0;for(auto&x:cy){u64 fr=x.first&~(T|N);int a=__builtin_popcountll(x.first&T),f=__builtin_popcountll(fr);switch(kind[x.second][a][f]){case 0:return false;case 1:if(f){T|=fr;ch=true;}break;case 2:if(f){N|=fr;ch=true;}break;case 4:if(f<bf){bf=f;pick=fr;}}}}
    if(!pick)return true; u64 b=pick&-pick; return solve(T|b,N)||solve(T,N|b); }
  bool allowed_[40][41]; Test(){for(int l=0;l<40;l++)for(int t=0;t<=40;t++)allowed_[l][t]=t<=l&&allowed(l,t); for(int l=3;l<40;l++)for(int a=0;a<=l;a++)for(int f=0;a+f<=l;f++){int lo=99,hi=-1,c=0;for(int t=a;t<=a+f;t++)if(allowed_[l][t]){lo=min(lo,t);hi=max(hi,t);c++;} kind[l][a][f]=c==0?0:c==f+1?3:lo==a+f?1:hi==a?2:4;} }
  bool upto(const Core&c,int L){ top=L;cy.clear();for(int r=0;r<c.n;r++)walk(c,r,r,1ull<<r,1);sort(cy.begin(),cy.end(),[](const pair<u64,int>&a,const pair<u64,int>&b){return a.second!=b.second?a.second<b.second:a.first<b.first;});cy.erase(unique(cy.begin(),cy.end()),cy.end()); return solve(0,0); }
  bool small(const Core&c){return upto(c,7);}                        // necessary: only the cycles with at most 7 points
  bool clean(const Core&c){return (c.n<=11||upto(c,11))&&upto(c,c.n);} };
static void join(Core&c,int x,int y){ int k=0;while(c.e[x][k]>=0)k++;c.e[x][k]=y;k=0;while(c.e[y][k]>=0)k++;c.e[y][k]=x; }
struct List{ vector<Core> v; unordered_set<Key,KH> seen; };
static const int SH=64;
int main(int ac,char**av){ int S=atoi(av[1]),M=atoi(av[2]),TH=atoi(av[3]);double lim=ac>4?atof(av[4]):1e18;auto t0=chrono::steady_clock::now();auto sec=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  map<pair<int,int>,vector<List>> L; vector<mutex> mu(SH); atomic<long> cand{0},tests{0}; atomic<bool> stop{false}; auto shard=[&](int m,int D)->vector<List>&{auto&x=L[{m,D}];if(x.empty())x.resize(SH);return x;};
  for(int m=3;m<=M;m++)for(int D=1;m+D<=S;D++)shard(m,D);
  Test T0; for(int n=3;n<=M&&2*n<=S;n++){Core c;memset(&c,-1,sizeof c);c.n=n;for(int i=0;i<n;i++)join(c,i,(i+1)%n);if(T0.clean(c)){L[{n,n}][0].v.push_back(c);}}
  for(int m=3;m<=M;m++)for(int D=min(m,S-m);D>=1;D--){ auto&src=L[{m,D}]; size_t tot=0;vector<const Core*> all;for(auto&l:src){unordered_set<Key,KH>().swap(l.seen);tot+=l.v.size();for(auto&c:l.v)all.push_back(&c);} if(!tot)continue;
    atomic<size_t> next{0}; vector<thread> th; for(int w=0;w<TH;w++)th.emplace_back([&]{ Test T; for(;;){size_t z=next++;if(z>=all.size()||stop)break; if((z&255)==0&&sec()>lim)stop=true; const Core&c=*all[z]; int o[36],d=0;for(int i=0;i<m;i++)if(c.e[i][2]<0)o[d++]=i;
        for(int k=1;m+k<=M&&(m+k)+(D+k-2)<=S;k++){ if(D+k-2<1)continue; auto&dst=L.find({m+k,D+k-2})->second; for(int i=0;i<d;i++)for(int j=i+1;j<d;j++){ Core h=c;h.n=m+k;int p=o[i];for(int q=0;q<k;q++){join(h,p,m+q);p=m+q;}join(h,p,o[j]);cand++; if(!T.small(h))continue; Key key=ident(h);int s=key.b%SH;{lock_guard<mutex> g(mu[s]);if(!dst[s].seen.insert(key).second)continue;} tests++; if(!T.clean(h))continue; lock_guard<mutex> g(mu[s]);dst[s].v.push_back(h);} } } }); for(auto&t:th)t.join();
    printf("m=%d D=%d clean=%zu  t=%.1f\n",m,D,tot,sec());fflush(stdout); if(stop){puts("TIME LIMIT, NOT COMPLETE");return 2;} vector<const Core*>().swap(all);for(auto&l:src)vector<Core>().swap(l.v); }
  printf("COMPLETE S=%d M=%d candidates %ld clean tests %ld wall %.1f threads %d\n",S,M,cand.load(),tests.load(),sec(),TH); }
