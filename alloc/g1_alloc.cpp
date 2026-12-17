// G1 (A2 ALLOC evidence). Reads graph6 (from geng) on stdin.
// Keeps graphs in the A2 local regime: 2-connected (geng -C), no C4 (geng -f), no C8,
// min degree 2, <=3 degree-2 vertices ("ports"), >=1 hub (deg>=4), hubs pairwise nonadjacent,
// every hub neighbour cubic. For each hub z computes S_z = set of lengths of cycles through z
// and measures how well S_z fills an interval (ALLOC = simultaneous length adjustments).
// Output: per-graph line for eligible graphs (stats), summary at end on stderr.
#include <iostream>
#include <string>
#include <vector>
#include <map>
#include <functional>
#include <algorithm>
using namespace std;
typedef unsigned long long u64;
static int n; static u64 adj[64]; static int deg[64];
static bool parse(const string&s){ // graph6, n<=62
  if(s.empty())return false; n=s[0]-63; if(n<1||n>62)return false;
  for(int i=0;i<n;i++)adj[i]=0; int k=0; size_t p=1; int bits=0,val=0;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bits==0){ if(p>=s.size())return false; val=s[p++]-63; bits=6;} bits--; if((val>>bits)&1){adj[i]|=1ULL<<j;adj[j]|=1ULL<<i;} k++; }
  for(int i=0;i<n;i++)deg[i]=__builtin_popcountll(adj[i]); return true; }
// has a cycle of exactly length L (bounded DFS from each min vertex)
static bool cycL(int L){
  for(int s=0;s<n;s++){
    // paths s->...->t with all vertices > s, length L-1, t adj s
    vector<pair<int,u64>> st; // iterative DFS: (vertex, visited) with depth = popcount-1
    function<bool(int,u64,int)> go=[&](int v,u64 vis,int d)->bool{
      if(d==L-1) return (adj[v]>>s)&1;
      u64 nb=adj[v]&~vis&~((2ULL<<s)-1);
      while(nb){int w=__builtin_ctzll(nb); nb&=nb-1; if(go(w,vis|1ULL<<w,d+1))return true;}
      return false; };
    if(go(s,1ULL<<s,0))return true; }
  return false; }
static u64 spec; static int z0;
static void dfsz(int v,u64 vis,int d){ // path from z0 through v, length d edges
  u64 nb=adj[v]&~vis;
  if(d>=2 && ((adj[v]>>z0)&1)) spec|=1ULL<<(d+1);
  while(nb){int w=__builtin_ctzll(nb); nb&=nb-1; if(w==z0)continue; dfsz(w,vis|1ULL<<w,d+1);} }
static u64 cyclesThrough(int z){ spec=0; z0=z; u64 nb=adj[z];
  // fix first neighbour a < closing neighbour to halve work: start from each a, close at any b (count both orders; set only)
  while(nb){int a=__builtin_ctzll(nb); nb&=nb-1; dfsz(a,(1ULL<<z)|(1ULL<<a),1);} return spec; }
int main(int argc,char**argv){
  ios::sync_with_stdio(false); string line; long long seen=0,elig=0;
  map<int,long long> worstGapHist; int printTop = argc>1?atoi(argv[1]):1000000; bool nof = argc>2 && string(argv[2])=="nofilter"; int addhub = argc>3?atoi(argv[3]):0; // addhub=d: input is block P, join new hub to its d degree-2 vertices
  while(getline(cin,line)){
    if(!parse(line))continue; seen++;
    if(addhub){ u64 d2=0; for(int i=0;i<n;i++) if(deg[i]==2) d2|=1ULL<<i; if(__builtin_popcountll(d2)!=addhub || n>=62) continue;
      int z=n; adj[z]=d2; u64 t=d2; while(t){int w=__builtin_ctzll(t); t&=t-1; adj[w]|=1ULL<<z;} n++; for(int i=0;i<n;i++)deg[i]=__builtin_popcountll(adj[i]); }
    int ports=0,hubs=0; bool ok=true; u64 hubm=0;
    for(int i=0;i<n;i++){ if(deg[i]<2){ok=false;break;} if(deg[i]==2)ports++; if(deg[i]>=4){hubs++;hubm|=1ULL<<i;} }
    if(!ok||(!nof&&ports>3)||hubs==0)continue;
    for(int i=0;i<n&&ok;i++) if((hubm>>i)&1){ if(adj[i]&hubm)ok=false; u64 nb=adj[i]; while(nb){int w=__builtin_ctzll(nb);nb&=nb-1; if(deg[w]!=3)ok=false;} }
    if(!ok&&!nof)continue;
    if(!nof && n>=8 && cycL(8))continue;      // no C8 (C4 excluded by geng -f)
    elig++;
    bool c16 = n>=16 && cycL(16);
    for(int z=0;z<n;z++) if((hubm>>z)&1){
      u64 S=cyclesThrough(z);
      int lo=__builtin_ctzll(S), hi=63-__builtin_clzll(S);
      // longest run of consecutive integers, and of consecutive even integers, in S
      int run=0,best=0,erun=0,ebest=0,maxgap=0,last=-1;
      for(int L=lo;L<=hi;L++){ if((S>>L)&1){run++; best=max(best,run); if(last>=0)maxgap=max(maxgap,L-last); last=L;} else run=0; }
      for(int L=(lo+1)/2*2;L<=hi;L+=2){ if((S>>L)&1){erun++; ebest=max(ebest,erun);} else erun=0; }
      worstGapHist[maxgap]++;
      // print: n hubdeg ports maxgap longestRun longestEvenRun lo hi spectrum g6
      if(printTop>0){ cout<<n<<' '<<deg[z]<<' '<<ports<<' '<<maxgap<<' '<<best<<' '<<ebest<<' '<<lo<<' '<<hi<<' '<<(c16?"C16":"-")<<' ';
        for(int L=lo;L<=hi;L++) if((S>>L)&1) cout<<L<<','; cout<<' '<<line<<'\n'; printTop--; }
    }
  }
  cerr<<"n="<<n<<" seen "<<seen<<" eligible "<<elig<<" | hub max-gap histogram:"; for(auto&p:worstGapHist)cerr<<' '<<p.first<<':'<<p.second; cerr<<'\n';
}
