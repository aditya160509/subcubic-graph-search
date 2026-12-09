// Fast GA2 test: short cycles Z (|Z|<=Zmax) listed ONCE, indexed by edge; sampled cycles C per length L,
// C OK if some Z sharing an edge with C has C xor Z = one cycle of length L+2. One thread per L.
// usage: gz2 Lmin Lmax samples Zmax seed < edgelist   -> L:stuck/sampled
#include <vector>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <algorithm>
#include <random>
#include <thread>
#include <mutex>
#include <string>
#include <functional>
using namespace std; int n,m,W; vector<vector<pair<int,int>>> a; vector<int> eu,ev;
typedef vector<uint64_t> BS; vector<BS> Zs; vector<vector<int>> byEdge;
// list short cycles once (each once: min vertex start, orientation by first<last edge id)
vector<char> onv; BS cur; int s0,firstE,Zmax;
void dz(int v,int len){ for(auto [w,e]:a[v]){ if(cur[e>>6]>>(e&63)&1) continue;
  if(w==s0&&len>=3){ if(e>firstE){ BS z=cur; z[e>>6]|=1ULL<<(e&63); int id=Zs.size(); Zs.push_back(z); for(int i=0;i<W;i++){uint64_t x=z[i];while(x){int b=__builtin_ctzll(x);x&=x-1;byEdge[i*64+b].push_back(id);}} } continue;}
  if(w<s0||onv[w]||len>=Zmax) continue; if(len==1) firstE=e; onv[w]=1;cur[e>>6]|=1ULL<<(e&63); dz(w,len+1); cur[e>>6]&=~(1ULL<<(e&63));onv[w]=0;}}
bool isCycle(const BS&x,int k){ vector<int> es; for(int i=0;i<W;i++){uint64_t y=x[i];while(y){es.push_back(i*64+__builtin_ctzll(y));y&=y-1;}}
 if((int)es.size()!=k) return false; vector<pair<int,int>> inc; for(int e:es){inc.push_back({eu[e],e});inc.push_back({ev[e],e});} sort(inc.begin(),inc.end());
 for(size_t i=0;i<inc.size();i+=2) if(i+1>=inc.size()||inc[i].first!=inc[i+1].first||(i+2<inc.size()&&inc[i+2].first==inc[i].first)) return false;
 // connectivity: walk
 auto nxt=[&](int v,int pe){ auto it=lower_bound(inc.begin(),inc.end(),make_pair(v,-1)); return it->second==pe?(it+1)->second:it->second; };
 int e0=es[0],v=ev[e0],pe=e0,steps=1; while(v!=eu[e0]){ int e=nxt(v,pe); v=(eu[e]==v?ev[e]:eu[e]); pe=e; if(++steps>k) return false;} return steps==k; }
mutex mo; vector<string> out;
void runL(int L,int S,int seed){ mt19937 rng(seed*1000+L); int got=0,stuck=0,tries=0; vector<char> on(n); vector<int> path; long long budget;
 BS C(W); int s;
 function<bool(int,int)> find=[&](int v,int len)->bool{ if(--budget<0) return false; auto nb=a[v]; shuffle(nb.begin(),nb.end(),rng);
  for(auto [w,e]:nb){ if(w==s&&len==L){path.push_back(e);return true;} if(on[w]||len>=L) continue; on[w]=1;path.push_back(e); if(find(w,len+1)) return true; path.pop_back();on[w]=0;} return false;};
 while(got<S&&tries<S*30){tries++; s=rng()%n; fill(on.begin(),on.end(),0); path.clear(); on[s]=1; budget=3000000; if(!find(s,1)) continue; got++;
  fill(C.begin(),C.end(),0); for(int e:path) C[e>>6]|=1ULL<<(e&63);
  vector<int> cand; for(int e:path) for(int id:byEdge[e]) cand.push_back(id); sort(cand.begin(),cand.end()); cand.erase(unique(cand.begin(),cand.end()),cand.end());
  bool ok=false; for(int id:cand){ BS x(W); int c=0; for(int i=0;i<W;i++){x[i]=C[i]^Zs[id][i]; c+=__builtin_popcountll(x[i]);} if(c==L+2&&isCycle(x,L+2)){ok=true;break;} }
  if(!ok) stuck++; }
 lock_guard<mutex> g(mo); out[L]=got?to_string(L)+":"+to_string(stuck)+"/"+to_string(got)+" ":""; }
int main(int c,char**v){int Lmin=atoi(v[1]),Lmax=atoi(v[2]),S=atoi(v[3]);Zmax=atoi(v[4]);int seed=atoi(v[5]);
 while(scanf("%d %d",&n,&m)==2){ a.assign(n,{}); eu.clear(); ev.clear(); Zs.clear(); byEdge.clear();W=(m+63)/64;for(int i=0;i<m;i++){int x,y;scanf("%d %d",&x,&y);eu.push_back(x);ev.push_back(y);a[x].push_back({y,i});a[y].push_back({x,i});}
 byEdge.resize(m); onv.assign(n,0); cur.assign(W,0); for(s0=0;s0<n;s0++){onv[s0]=1;dz(s0,1);onv[s0]=0;}
 if(0) fprintf(stderr,"short cycles <= %d: %zu\n",Zmax,Zs.size()); out.assign(Lmax+1,""); vector<thread> th;
 for(int L=Lmin;L<=Lmax;L++) th.emplace_back(runL,L,S,seed); for(auto&t:th) t.join(); printf("n=%d ",n); for(auto&s:out) printf("%s",s.c_str()); printf("\n"); fflush(stdout);} }
