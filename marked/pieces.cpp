// Two-terminal dyadic-free pieces (max deg 3, no 4-cycles) of cost a=8(D-2)-n+2tau<=15.
// For each terminal pair s!=t with deg<=2: P = set of s-t path vertex-counts. Prints "a mask" lines (dedup by min a per mask).
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long ull;
int n; unsigned A[64]; ull Pm; int tgt; bool cyc_bad;
int deg(int v){return __builtin_popcount(A[v]);}
void cyc(int root,int v,unsigned vis,int len){ if(cyc_bad) return;
  unsigned y=A[v]&~vis; if((A[v]>>root&1)&&len>=3){ if((len&(len-1))==0) {cyc_bad=true;return;} }
  y&=~((2u<<root)-1); while(y){int w=__builtin_ctz(y);y&=y-1;cyc(root,w,vis|1u<<w,len+1);} }
void path(int v,unsigned vis,int len){ if(v==tgt){Pm|=1ull<<len;return;} unsigned y=A[v]&~vis; while(y){int w=__builtin_ctz(y);y&=y-1;path(w,vis|1u<<w,len+1);} }
int main(){ string s; map<ull,int> best; long cnt=0,good=0;
 while(cin>>s){ n=s[0]-63; memset(A,0,sizeof A); int k=0; for(int j=0;j<n;j++)for(int i=0;i<j;i++){ if(((s[1+k/6]-63)>>(5-k%6))&1){A[i]|=1u<<j;A[j]|=1u<<i;} k++; }
  cnt++; int D=0; for(int v=0;v<n;v++) D+=3-deg(v);
  int tau=0; for(int a=0;a<n;a++)for(int b=a+1;b<n;b++) if(A[a]>>b&1) for(int c=b+1;c<n;c++) if((A[a]>>c&1)&&(A[b]>>c&1)) tau++;
  int cost=8*(D-2)-n+2*tau; if(cost>15) continue;
  cyc_bad=false; for(int r=0;r<n&&!cyc_bad;r++) cyc(r,r,1u<<r,1); if(cyc_bad) continue; good++;
  for(int a=0;a<n;a++) if(deg(a)<=2) for(int b=a+1;b<n;b++) if(deg(b)<=2){ tgt=b;Pm=0;path(a,1u<<a,1); auto it=best.find(Pm); if(it==best.end()||it->second>cost) best[Pm]=cost; }
 }
 fprintf(stderr,"graphs %ld dyadic-free cost<=15 %ld masks %zu\n",cnt,good,best.size());
 for(auto&p:best) printf("%d %llu\n",p.second,p.first);
}
