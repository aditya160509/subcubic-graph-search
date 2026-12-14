// Census for the marked-eligible capping lemma (C143 M1): connected dyadic-free graphs (no 4-, 8-, 16-, 32-cycle),
// min degree >= 2, with at most 4 vertices of degree 2 (all others degree >= 3). Prints each with its degree-2 count.
#include <cstdio>
#include <cstring>
#include <vector>
#include <string>
#include <iostream>
#ifndef MAXD2
#define MAXD2 4
#endif
using namespace std;
int n; vector<int> adj[40]; bool vis[40]; int start; unsigned long long lens; bool bad;
void dfs(int v,int d){ if(bad) return; for(int u:adj[v]){ if(u==start&&d>=3){ if(d==8||d==16||d==32) {bad=true;return;} } else if(!vis[u]&&u>start&&d<32){vis[u]=1;dfs(u,d+1);vis[u]=0;} } }
int main(int argc,char**argv){ string s; long tot=0,hit=0;
  while(getline(cin,s)){ if(s.empty())continue; n=s[0]-63; for(int i=0;i<n;i++)adj[i].clear(); int k=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){int b=(s[1+k/6]-63)>>(5-k%6)&1;k++; if(b){adj[i].push_back(j);adj[j].push_back(i);}}
    int d2=0; bool ok=true; for(int i=0;i<n;i++){ if(adj[i].size()<2) ok=false; if(adj[i].size()==2) d2++; } if(!ok||d2>MAXD2) continue; tot++;
    bad=false; for(start=0;start<n&&!bad;start++){memset(vis,0,sizeof vis);vis[start]=1;dfs(start,1);} if(bad) continue;
    hit++; int mx=0; for(int i=0;i<n;i++) mx=max(mx,(int)adj[i].size()); printf("n=%d deg2=%d maxdeg=%d %s\n",n,d2,mx,s.c_str()); }
  fprintf(stderr,"candidates %ld dyadic-free %ld\n",tot,hit); }
