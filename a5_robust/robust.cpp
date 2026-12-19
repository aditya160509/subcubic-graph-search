// Dyadic-cycle robustness of cyclically 4-edge-connected cubic graphs (n<=32, graph6 on stdin).
// Per graph asks whether every set F of a given type is avoided by some C4/C8/C16/C32:
//  V1 any vertex | V2 any two vertices | N1 closed neighbourhood N[z] | E3 any three edges | P2 two vertex-disjoint dyadic cycles
#include <iostream>
#include <vector>
#include <map>
#include <array>
#include <string>
#include <algorithm>
#include <functional>
#include <cassert>
#include <cstring>
#include <cstdio>
#include <cstdint>
using namespace std; typedef uint64_t U; typedef uint32_t W;
int n; int nb[32][3],eid[32][32]; vector<pair<W,U>> C; 
static void dfs(int s,int v,W vis,U em,int len,int first){
  for(int i=0;i<3;i++){int w=nb[v][i]; 
    if(w==s&&len>=4&&!(len&(len-1))&&first<v) C.push_back({vis,em|1ull<<eid[v][w]});
    if(w>s&&!(vis>>w&1)&&len<n) dfs(s,w,vis|1u<<w,em|1ull<<eid[v][w],len+1,len==1?w:first);}
}
bool i4(){ // no edge cut of size <=3 with both sides >=2 vertices: remove each pair of edges, look for a bridge with both sides >=2 vertices
  vector<array<int,2>> E; for(int a=0;a<n;a++)for(int i=0;i<3;i++)if(nb[a][i]>a)E.push_back({a,nb[a][i]});
  int m=E.size();
  for(int x=0;x<m;x++)for(int y=x+1;y<m;y++){
    int disc[32],low[32],sz[32],t=0; memset(disc,0,sizeof disc); bool bad=false;
    function<void(int,int)> f=[&](int v,int pe){disc[v]=low[v]=++t;sz[v]=1;
      for(int i=0;i<3;i++){int w=nb[v][i],e=eid[v][w]; if(e==pe||(E[x][0]==min(v,w)&&E[x][1]==max(v,w))||(E[y][0]==min(v,w)&&E[y][1]==max(v,w)))continue;
        if(!disc[w]){f(w,e);low[v]=min(low[v],low[w]);sz[v]+=sz[w]; if(low[w]>disc[v]&&sz[w]>=2&&n-sz[w]>=2)bad=true;}
        else low[v]=min(low[v],disc[w]);}};
    f(0,-1); if(t<n||bad) return false;}
  return true;}
bool hitsV(int k,W F){ // is there a vertex set of size <=k (extending F) meeting all cycles
  for(auto&c:C) if(!(c.first&F)){ if(!k) return false; for(W r=c.first;r;r&=r-1) if(hitsV(k-1,F|(r&-r))) return true; return false;} return true;}
bool hitsE(int k,U F){
  for(auto&c:C) if(!(c.second&F)){ if(!k) return false; for(U r=c.second;r;r&=r-1) if(hitsE(k-1,F|(r&-r))) return true; return false;} return true;}
int main(int ac,char**){ bool T2=ac>1; map<int,map<int,long>> HV,HE; // any argument: also histogram of minimum vertex / edge transversals
  string s; map<int,array<long,7>> T; map<int,vector<string>> ex[5];
  while(getline(cin,s)){ if(s.empty()||s[0]=='>')continue; n=s[0]-63; int d[32]={0},bit=0; int ne=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++,bit++) if((s[1+bit/6]-63)>>(5-bit%6)&1){assert(d[i]<3&&d[j]<3);nb[i][d[i]++]=j;nb[j][d[j]++]=i;eid[i][j]=eid[j][i]=ne++;}
    for(int i=0;i<n;i++)assert(d[i]==3);
    auto&t=T[n]; t[0]++; if(!i4())continue; t[1]++;
    C.clear(); for(int v=0;v<n;v++)dfs(v,v,1u<<v,0,1,-1);
    sort(C.begin(),C.end(),[](auto&a,auto&b){return __builtin_popcount(a.first)<__builtin_popcount(b.first);});
    if(T2){int k=1;while(!hitsV(k,0))k++;HV[n][k]++;k=1;while(!hitsE(k,0))k++;HE[n][k]++;}
    bool f[5]={hitsV(1,0),hitsV(2,0),false,hitsE(3,0),true};
    for(int z=0;z<n&&!f[2];z++){W F=1u<<z;for(int i=0;i<3;i++)F|=1u<<nb[z][i]; bool all=true; for(auto&c:C)if(!(c.first&F)){all=false;break;} f[2]=all;}
    for(size_t i=0;i<C.size()&&f[4];i++)for(size_t j=i+1;j<C.size();j++)if(!(C[i].first&C[j].first)){f[4]=false;break;}
    for(int i=0;i<5;i++)if(f[i]){t[2+i]++; if(ex[i][n].size()<3)ex[i][n].push_back(s);} }
  puts("n read i4 | failures: V1 V2 N1 E3 P2");
  for(auto&[k,t]:T){printf("%d",k);for(long x:t)printf(" %ld",x);puts("");}
  for(auto&[k,h]:HV){printf("tauV %d:",k);for(auto&[a,b]:h)printf(" %d:%ld",a,b);puts("");}
  for(auto&[k,h]:HE){printf("tauE %d:",k);for(auto&[a,b]:h)printf(" %d:%ld",a,b);puts("");}
  const char*nm[]={"V1","V2","N1","E3","P2"}; for(int i=0;i<5;i++)for(auto&[k,v]:ex[i])for(auto&g:v)printf("ex %s %d %s\n",nm[i],k,g.c_str());
}
