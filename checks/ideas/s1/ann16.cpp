// S1: anneal cubic graphs (n vertices, girth>=G) to kill all cycles of length T (default 16).
// Move: double edge swap (ab,cd)->(ac,bd). Cost = #T-cycles + big*(#cycles shorter than G).
// Prints graph edge list when cost==0. usage: ann16 n G T iters seed
#include <vector>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <cmath>
#include <algorithm>
using namespace std; int n,G,T; vector<array<int,3>> adj; mt19937 rng;
long long cnt[40]; vector<char> on; int s;
void dfs(int v,int len,int K){ for(int w:adj[v]){ if(w==s&&len>=3){ cnt[len]++; continue;} if(w<s||on[w]||len>=K) continue; on[w]=1; dfs(w,len+1,K); on[w]=0; } }
long long cost(){ for(int i=0;i<40;i++) cnt[i]=0; on.assign(n,0); for(s=0;s<n;s++){on[s]=1;dfs(s,1,T+2);on[s]=0;}
 long long c=cnt[T]/2 + (cnt[T+2]==0?500:0); for(int L=3;L<G;L++) c+=1000*cnt[L]/2; return c; }
bool has(int a,int b){ for(int x:adj[a]) if(x==b) return true; return false; }
void rep(int a,int o,int nw){ for(int&x:adj[a]) if(x==o){x=nw;return;} }
int main(int c,char**v){ n=atoi(v[1]);G=atoi(v[2]);T=atoi(v[3]);long long it=atoll(v[4]);rng.seed(atoi(v[5]));
 // random cubic multigraph-free start via repeated pairing
 while(true){ vector<int> p; for(int i=0;i<n;i++) for(int k=0;k<3;k++) p.push_back(i); shuffle(p.begin(),p.end(),rng);
  adj.assign(n,{-1,-1,-1}); vector<int> d(n,0); bool ok=true;
  for(size_t i=0;i<p.size();i+=2){int a=p[i],b=p[i+1]; if(a==b||(d[a]&&has(a,b))){ok=false;break;} adj[a][d[a]++]=b; adj[b][d[b]++]=a;}
  if(ok) break; }
 long long cur=cost(); double temp=2.0;
 for(long long t=0;t<it&&cur>0;t++){ int a=rng()%n,b=adj[a][rng()%3],cc=rng()%n,dd=adj[cc][rng()%3];
  if(a==cc||a==dd||b==cc||b==dd||has(a,cc)||has(b,dd)) continue;
  rep(a,b,cc);rep(b,a,dd);rep(cc,dd,a);rep(dd,cc,b); long long nc=cost();
  if(nc<=cur||exp((cur-nc)/temp)>(rng()%1000000)/1e6) cur=nc; else {rep(a,cc,b);rep(b,dd,a);rep(cc,a,dd);rep(dd,b,cc);}
  temp=max(0.05,temp*0.9995); }
 if(cur==0){ printf("HIT n=%d\n",n); for(int i=0;i<n;i++) for(int x:adj[i]) if(i<x) printf("%d %d\n",i,x); } else printf("best %lld\n",cur); }
