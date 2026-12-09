// read graph6 lines (cubic); print "n m\n edges" blocks for cyclically 4-edge-connected ones (no cyclic edge cut of size <=3).
#include <cstdio>
#include <cstring>
#include <vector>
#include <string>
#include <iostream>
using namespace std;
int main(){ string s; while(getline(cin,s)){ if(s.empty()) continue; int n=s[0]-63; vector<pair<int,int>> E; int k=0;
  for(int j=1;j<n;j++) for(int i=0;i<j;i++){ int byte=1+k/6, bit=5-k%6; if(((s[byte]-63)>>bit)&1) E.push_back({i,j}); k++; }
  int m=E.size(); vector<vector<pair<int,int>>> a(n); for(int e=0;e<m;e++){a[E[e].first].push_back({E[e].second,e});a[E[e].second].push_back({E[e].first,e});}
  bool bad=false; vector<int> comp(n);
  auto test=[&](int x,int y,int z){ // remove edges, check >=2 components containing cycles
    fill(comp.begin(),comp.end(),-1); int nc=0; vector<int> V(1,0),Ecnt(1,0);
    for(int s0=0;s0<n;s0++) if(comp[s0]<0){ vector<int> st{s0}; comp[s0]=nc; int vc=0,ec2=0; while(!st.empty()){int v=st.back();st.pop_back();vc++; for(auto[w,e]:a[v]){ if(e==x||e==y||e==z) continue; ec2++; if(comp[w]<0){comp[w]=nc;st.push_back(w);} }}
      if(nc==0){V[0]=vc;Ecnt[0]=ec2/2;} else {V.push_back(vc);Ecnt.push_back(ec2/2);} nc++; }
    if(nc<2) return false; int cyc=0; for(int i=0;i<nc;i++) if(Ecnt[i]>=V[i]) cyc++; return cyc>=2; };
  for(int x=0;x<m&&!bad;x++) for(int y=x;y<m&&!bad;y++) for(int z=y;z<m&&!bad;z++) if(test(x,y,z)) bad=true;
  if(!bad){ printf("%d %d\n",n,m); for(auto[u,v]:E) printf("%d %d\n",u,v); } } }
