// G2 (A5-37-D evidence). graph6 cubic graphs on stdin (n<=62).
// For every vertex z: (1) does G-z have a dyadic cycle (4,8,16,32)? shortest one?
// (2) WALK mechanism: start from short cycles (len<=SH) avoiding z; a move XORs the current cycle
//     with a short cycle S avoiding z such that the result is ONE cycle (S meets it in one path).
//     Is a dyadic-length cycle reachable? min number of moves? (BFS, state cap)
// Output per (graph,z): n z girth dyadicExists minDyadic walkFound walkSteps statesExplored g6
#include <iostream>
#include <string>
#include <vector>
#include <unordered_set>
#include <deque>
#include <algorithm>
#include <functional>
using namespace std;
typedef unsigned long long u64; typedef __uint128_t u128;
int n,m; u64 adj[64]; int eid[64][64]; int eu[200],ev[200];
bool parse(const string&s){ n=s[0]-63; if(n<1||n>62)return false; for(int i=0;i<n;i++)adj[i]=0; size_t p=1;int bits=0,val=0;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(!bits){ if(p>=s.size())return false; val=s[p++]-63; bits=6;} bits--; if((val>>bits)&1){adj[i]|=1ULL<<j;adj[j]|=1ULL<<i;} }
  m=0; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) if((adj[i]>>j)&1){eid[i][j]=eid[j][i]=m; eu[m]=i; ev[m]=j; m++;} return m<=128; }
static inline bool isDy(int L){ return L==4||L==8||L==16||L==32; }
struct H{ size_t operator()(const u128&x)const{ return (size_t)(x ^ (x>>64))*0x9E3779B97F4A7C15ULL; } };
vector<u128> shortCyc; vector<u64> shortVerts;
// enumerate all cycles of length <= SH (each once: min vertex s, direction by second<last)
void enumShort(int SH){ shortCyc.clear(); shortVerts.clear();
  for(int s=0;s<n;s++){ vector<int> path={s};
    // DFS
    struct F{int v; u64 nb;}; vector<F> st; u64 vis=1ULL<<s; u128 em=0;
    vector<u128> emst={0};
    function<void(int,u64,u128,int)> go=[&](int v,u64 vis,u128 em,int d){
      if(d>=2 && ((adj[v]>>s)&1) && path[1]<v){ u128 c=em|((u128)1<<eid[v][s]); shortCyc.push_back(c); shortVerts.push_back(vis);} 
      if(d>=SH-1)return;
      u64 nb=adj[v]&~vis&~((2ULL<<s)-1);
      while(nb){int w=__builtin_ctzll(nb); nb&=nb-1; path.push_back(w); go(w,vis|1ULL<<w,em|((u128)1<<eid[v][w]),d+1); path.pop_back();}
    };
    go(s,vis,0,0);
  } }
// is edge set a single cycle? (all degrees 0 or 2 and connected)
bool singleCycle(u128 c, u64 &verts, int &len){
  int dg[64]={0}; verts=0; len=0; u128 x=c;
  while(x){ int e = (x&~(u64)0)? __builtin_ctzll((u64)x) : 64+__builtin_ctzll((u64)(x>>64)); x&=x-1; dg[eu[e]]++; dg[ev[e]]++; verts|=1ULL<<eu[e]; verts|=1ULL<<ev[e]; len++; }
  for(int i=0;i<n;i++) if(dg[i]!=0&&dg[i]!=2) return false;
  // connectivity over edges
  int s=__builtin_ctzll(verts); u64 seen=1ULL<<s, fr=seen;
  while(fr){ u64 nf=0; u64 f=fr; while(f){int v=__builtin_ctzll(f); f&=f-1; u64 nb=adj[v]&verts&~seen; u64 t=nb; while(t){int w=__builtin_ctzll(t); t&=t-1; if((c>>eid[v][w])&1){ nf|=1ULL<<w; }} } nf&=~seen; seen|=nf; fr=nf; }
  return seen==verts; }
int minDyadicAvoid(int z){ // shortest dyadic cycle in G-z via bounded DFS up to 32
  for(int L: {4,8,16,32}){ if(L>n-1)break;
    for(int s=0;s<n;s++){ if(s==z)continue; u64 forb=(1ULL<<z);
      function<bool(int,u64,int)> go=[&](int v,u64 vis,int d)->bool{ if(d==L-1) return (adj[v]>>s)&1; u64 nb=adj[v]&~vis&~forb&~((2ULL<<s)-1); while(nb){int w=__builtin_ctzll(nb); nb&=nb-1; if(go(w,vis|1ULL<<w,d+1))return true;} return false; };
      if(go(s,1ULL<<s,0)) return L; } }
  return 0; }
int girth(){ int g=99; for(size_t i=0;i<shortCyc.size();i++){ int l=0; u128 x=shortCyc[i]; while(x){x&=x-1;l++;} g=min(g,l);} return g; }
int main(int argc,char**argv){ int SH = argc>1?atoi(argv[1]):8; long cap = argc>2?atol(argv[2]):300000; string line;
  long tot=0, walkFail=0;
  while(getline(cin,line)){ if(line.empty()||!parse(line))continue; enumShort(SH); int g=girth();
    vector<int> slen(shortCyc.size()); for(size_t i=0;i<shortCyc.size();i++){int l=0;u128 x=shortCyc[i];while(x){x&=x-1;l++;} slen[i]=l;}
    for(int z=0;z<n;z++){ tot++;
      int md=minDyadicAvoid(z);
      // BFS
      vector<int> av; for(size_t i=0;i<shortCyc.size();i++) if(!((shortVerts[i]>>z)&1)) av.push_back(i);
      unordered_set<u128,H> seen; deque<pair<u128,int>> q; int found=-1; long expl=0;
      for(int i:av){ if(seen.insert(shortCyc[i]).second){ q.push_back({shortCyc[i],0}); if(isDy(slen[i])){found=0;} } }
      while(found<0 && !q.empty() && (long)seen.size()<cap){ auto [c,d]=q.front(); q.pop_front(); expl++;
        for(int i:av){ u128 nc=c^shortCyc[i]; if(!nc)continue; if(seen.count(nc))continue; u64 vv; int len; if(!singleCycle(nc,vv,len))continue; if((vv>>z)&1)continue;
          seen.insert(nc); if(isDy(len)){found=d+1;break;} q.push_back({nc,d+1}); } }
      if(md && found<0) walkFail++;
      cout<<n<<' '<<z<<' '<<g<<' '<<(md?1:0)<<' '<<md<<' '<<(found>=0?1:0)<<' '<<found<<' '<<seen.size()<<' '<<line<<'\n'; }
  }
  cerr<<"pairs "<<tot<<" walkFail(dyadic exists but walk did not reach one) "<<walkFail<<'\n'; }
