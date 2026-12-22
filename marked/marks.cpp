// stdin: graph6 cores (max degree 3). Marked vertex = triangle. Lists EVERY marking whose expansion is dyadic-free
// (cycle of length L with t marks gives exactly the lengths L+t..L+2t). Prints core, mask, n, D, e=n-2t-8(D-2), portmark flag.
#include <cstdio>
#include <cstring>
#include <vector>
#include <algorithm>
using namespace std;typedef unsigned U;int n;U A[32];vector<pair<int,U>>C;
void go(int r,int x,U us,int L){for(U y=A[x]&~us&~((2u<<r)-1);y;y&=y-1){int v=__builtin_ctz(y);U w=us|1u<<v;if(L+1>2&&A[v]>>r&1)C.push_back({L+1,w});go(r,v,w,L+1);}}
bool bad(int L,int t){if(L==3&&!t)return 1;for(int p:{4,8,16,32,64})if(L+t<=p&&p<=L+2*t)return 1;return 0;}
bool B[33][33];U ports;long tot=0,totp=0;char s[99];int e0;vector<vector<int>>at;int ord[32];
bool okc(int i,U T,U dec){int L=C[i].first;U c=C[i].second;int a=__builtin_popcount(c&T),f=__builtin_popcount(c&~dec);for(int t=a;t<=a+f;t++)if(!B[L][t])return 1;return 0;}
void rec(int k,U T,U dec){if(k==n){int t=__builtin_popcount(T);bool p=T&ports;tot++;totp+=p;printf("%.*s %u n=%d D=%d e=%d port=%d\n",(int)strcspn(s,"\n"),s,T,n+2*t,__builtin_popcount(ports),e0,p);return;}
 int v=ord[k];for(int b=0;b<2;b++){U T2=T|(U)b<<v,d2=dec|1u<<v;bool f=1;for(int i:at[v])if(!okc(i,T2,d2)){f=0;break;}if(f)rec(k+1,T2,d2);}}
int main(){long g=0;while(fgets(s,99,stdin)){g++;n=s[0]-63;memset(A,0,sizeof A);int k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)if((s[1+k/6]-63)>>(5-k%6)&1)A[i]|=1u<<j,A[j]|=1u<<i;
 ports=0;for(int i=0;i<n;i++)if(__builtin_popcount(A[i])<3)ports|=1u<<i;e0=n-8*(__builtin_popcount(ports)-2);
 C.clear();for(int r=0;r<n;r++)go(r,r,1u<<r,1);sort(C.begin(),C.end());C.erase(unique(C.begin(),C.end()),C.end());for(int L=3;L<=n;L++)for(int t=0;t<=L;t++)B[L][t]=bad(L,t);
 at.assign(n,{});vector<pair<int,int>>w;for(size_t i=0;i<C.size();i++)for(int v=0;v<n;v++)if(C[i].second>>v&1)at[v].push_back(i);
 vector<double>sc(n,0);for(auto&c:C)for(int v=0;v<n;v++)if(c.second>>v&1)sc[v]+=c.first<=6?1000.0/(c.first*c.first):0.01;for(int v=0;v<n;v++)ord[v]=v;sort(ord,ord+n,[&](int a,int b){return sc[a]>sc[b];});
 rec(0,0,0);}
 fprintf(stderr,"n=%d cores=%ld markings=%ld with marked port=%ld\n",n,g,tot,totp);}
