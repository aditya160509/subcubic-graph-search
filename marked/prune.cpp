// PRUNE hook for nauty's geng: reject a graph if no marking of its vertices is valid.
// Marking: marked vertex = triangle; a cycle with l vertices, t marked, gives lengths l+t..l+2t, none may be 4,8,16,32,64; a cycle of length 3 needs t>=1.
// Sound: geng builds by adding vertices, so each intermediate graph is an induced subgraph and its cycles are cycles of the final graph.
#include <cstring>
#include <vector>
#include <algorithm>
typedef unsigned int graph; /* nauty setword for WORDSIZE=32, vertex 0 = top bit */
using namespace std;typedef unsigned U;
static int N;static U A[32];struct Cy{int l;U c;};static vector<Cy> C;static bool BD[33][33];static bool init=0;static vector<int> at[32];static int ord_[32];
static bool okr[33][33][33]; // l, a, f : some t in a..a+f allowed
static void go(int r,int x,U us,int L){for(U y=A[x]&~us&~((2u<<r)-1);y;y&=y-1){int v=__builtin_ctz(y);U w=us|1u<<v;if(L+1>2&&(A[v]>>r&1))C.push_back({L+1,w});go(r,v,w,L+1);}}
static bool rec(int k,U T,U dec){if(k==N)return true;int v=ord_[k];for(int b=0;b<2;b++){U T2=T|(U)b<<v,d2=dec|1u<<v;bool f=1;for(int i:at[v]){U c=C[i].c;if(!okr[C[i].l][__builtin_popcount(c&T2)][__builtin_popcount(c&~d2)]){f=0;break;}}if(f&&rec(k+1,T2,d2))return true;}return false;}
extern "C" int markprune(graph*g,int n,int maxn){
 if(!init){init=1;for(int l=3;l<33;l++)for(int t=0;t<=l;t++){bool b=(l==3&&!t);for(int p=4;p<=64;p*=2)if(l+t<=p&&p<=l+2*t)b=1;BD[l][t]=b;}for(int l=3;l<33;l++)for(int a=0;a<=l;a++)for(int f=0;a+f<=l;f++){bool o=0;for(int t=a;t<=a+f;t++)o|=!BD[l][t];okr[l][a][f]=o;}}
 if(n<6)return 0;N=n;for(int i=0;i<n;i++){A[i]=0;for(int j=0;j<n;j++)if(g[i]>>(31-j)&1)A[i]|=1u<<j;}
 C.clear();for(int r=0;r<n;r++)go(r,r,1u<<r,1);if(C.empty())return 0;sort(C.begin(),C.end(),[](const Cy&a,const Cy&b){return a.c!=b.c?a.c<b.c:a.l<b.l;});C.erase(unique(C.begin(),C.end(),[](const Cy&a,const Cy&b){return a.c==b.c;}),C.end());sort(C.begin(),C.end(),[](const Cy&a,const Cy&b){return a.l<b.l;});
 double sc[32]={0};for(int v=0;v<n;v++)at[v].clear();for(size_t i=0;i<C.size();i++)for(U y=C[i].c;y;y&=y-1){int v=__builtin_ctz(y);at[v].push_back(i);sc[v]+=C[i].l<=6?1000.0/(C[i].l*C[i].l):0.01;}
 for(int v=0;v<n;v++)ord_[v]=v;sort(ord_,ord_+n,[&](int a,int b){return sc[a]>sc[b]||(sc[a]==sc[b]&&a<b);});return !rec(0,0,0);}
