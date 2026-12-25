#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <algorithm>
#include <cstdint>
using namespace std; typedef uint64_t U;
int N,D,M,R0,X0,ne,ex[5]={0,0,2,4,6},lo_[5]={0,1,3,2,5},hi_[5]={0,2,6,6,14};int eu[64],ev[64],nb[40][3],ei[40][3];
struct C{U v,e;int L;};vector<C> cyc,cs;long nJ=0,sol=0,nodes=0;bool dump=0;
int typ[40];/*-1 undecided*/ int arm[8],armt[8],na;int uvx;
static bool pw(int a,int b){for(int q=4;q<=256;q*=2)if(a<=q&&q<=b)return 1;return 0;}
static char st(int lo,int hi,int k){int g=0;for(int t=0;t<=k;t++)g+=!pw(lo+t,hi+2*t);return g==0?0:g==k+1?2:1;}
static char tab[160][160][32],arr[160][160][32][8];
static void init(){for(int l=0;l<160;l++)for(int d=0;d<160;d++)for(int k=0;k<32;k++){tab[l][d][k]=st(l,l+d,k);}
 for(int l=0;l<160;l++)for(int d=0;d<160;d++)for(int k=0;k<32;k++)for(int r=0;r<8;r++){bool g=0;for(int j=0;j<=r&&!g;j++)for(int z=0;z<=k+j&&!g;z++)g=!pw(l+j+z,l+d+j+2*z);arr[l][d][k][r]=g;}}
static void allcyc(int cap){cyc.clear();struct S{int x;U v,e;int L;};vector<S> s;for(int r=0;r<N;r++){s.push_back({r,U(1)<<r,0,0});while(!s.empty()){S t=s.back();s.pop_back();for(int i=0;i<3;i++){int y=nb[t.x][i],e=ei[t.x][i];
  if(t.e>>e&1||e==uvx)continue;if(y==r&&t.L>=2){int a=__builtin_ctzll(0)*0;(void)a;U ee=t.e|U(1)<<e;int f=-1,g=-1;for(int j=0;j<3;j++)if(ee>>ei[r][j]&1){if(f<0)f=ei[r][j];else g=ei[r][j];}(void)g;
    // one orientation: first edge used at r has the smaller index than the closing edge
    if(e>f||f==e){int first=-1;for(int j=0;j<3;j++)if((t.e>>ei[r][j]&1))first=ei[r][j];if(first<e)cyc.push_back({t.v,ee,t.L+1});}continue;}
  if(y<=r||t.v>>y&1||t.L+1>=cap)continue;s.push_back({y,t.v|U(1)<<y,t.e|U(1)<<e,t.L+1});}}}
 sort(cyc.begin(),cyc.end(),[](const C&a,const C&b){return a.L<b.L;});}
static U und;static int spec; // undecided vertices; pieces with extra left (only in the outer loop)
static void found(){sol++;if(dump){printf("S");for(int i=0;i<ne;i++)printf(" %d-%d",eu[i],ev[i]);printf(" | uv %d-%d | T",eu[uvx],ev[uvx]);for(int i=0;i<N;i++)printf("%s%d",i?",":" ",typ[i]);printf(" | A");for(int i=0;i<na;i++)printf(" %d:%d",arm[i],armt[i]);puts("");}}
#ifndef Q
#define Q 64
#endif
struct W{unsigned char lo[Q],hi[Q],k[Q],sc[Q];};static vector<int> vc[40];static int nq;
static inline unsigned char score(int i,int lo,int hi,int k,int R,U al){if(!arr[lo][hi-lo][k][(cs[i].e&al)?R:0])return 0;char t=tab[lo][hi-lo][k];return t==2?200:t==0?1:1+k;} // 0 dead, 1 needs an arm, 1+k open, 200 fine
static bool evalc(const C&c,int R,U al,int&lo,int&hi,int&k){lo=hi=c.L;U w=c.v&~und;k=__builtin_popcountll(c.v&und);while(w){int x=__builtin_ctzll(w);w&=w-1;lo+=lo_[typ[x]];hi+=hi_[typ[x]];}
 for(int i=0;i<na;i++)if(c.e>>arm[i]&1)lo+=1+lo_[armt[i]],hi+=1+hi_[armt[i]];return arr[lo][hi-lo][k][(c.e&al)?R:0];}
static void slow(int R,U al){nodes++;for(auto&c:cyc){int lo,hi,k;if(!evalc(c,R,al,lo,hi,k))return;}
 if(und){int x=__builtin_ctzll(und);und^=U(1)<<x;for(int t=0;t<2;t++){typ[x]=t;slow(R,al);}typ[x]=-1;und^=U(1)<<x;return;}
 if(R){U w=al,a2=al;while(w){int e=__builtin_ctzll(w);w&=w-1;for(int t=0;t<2;t++){arm[na]=e;armt[na]=t;na++;slow(R-1,a2);na--;}a2&=~(U(1)<<e);}return;}
 found();}
static void rec(int R,U al,const W&w);
static void fresh(int R,U al){W w;memset(&w,200,sizeof w);for(int i=0;i<nq;i++){int lo,hi,k;if(!evalc(cs[i],R,al,lo,hi,k))return;w.lo[i]=lo;w.hi[i]=hi;w.k[i]=k;w.sc[i]=score(i,lo,hi,k,R,al);}rec(R,al,w);}
static void rec(int R,U al,const W&w){nodes++;unsigned char m=200;for(int i=0;i<Q;i++)m=min(m,w.sc[i]);if(m==0)return;if(m==200){slow(R,al);return;}
 int b=0;while(w.sc[b]!=m)b++;
 if(m==1){U e0=cs[b].e&al,a2=al;if(!R)return;U I=e0,used=0;int pack=0;for(int i=b;i<nq;i++)if(w.sc[i]==1){U z=cs[i].e&al;I&=z;if(!(z&used)){used|=z;if(++pack>R)return;}}
  if(R==1)e0=I;while(e0){int e=__builtin_ctzll(e0);e0&=e0-1;for(int t=0;t<2;t++){arm[na]=e;armt[na]=t;na++;fresh(R-1,a2);na--;}a2&=~(U(1)<<e);}return;}
 int x=__builtin_ctzll(cs[b].v&und);und^=U(1)<<x;for(int t=0;t<2;t++){typ[x]=t;W z=w;bool dead=0;for(int i:vc[x]){z.lo[i]+=t;z.hi[i]+=2*t;z.k[i]--;if(!(z.sc[i]=score(i,z.lo[i],z.hi[i],z.k[i],R,al))){dead=1;break;}}if(!dead)rec(R,al,z);}
 typ[x]=-1;und^=U(1)<<x;}
static void place(int x,int extra,int R,int le,int lt){
 if(extra==0){fresh(R,(((U)1<<ne)-1)&~(U(1)<<uvx));return;}
 if(x<N){place(x+1,extra,R,le,lt);if(und>>x&1)for(int t=2;t<5;t++)if(ex[t]<=extra){und^=U(1)<<x;typ[x]=t;place(x+1,extra-ex[t],R,le,lt);typ[x]=-1;und^=U(1)<<x;}return;}
 if(R)for(int e=le;e<ne;e++)if(e!=uvx)for(int t=e==le?lt:2;t<5;t++)if(ex[t]<=extra){arm[na]=e;armt[na]=t;na++;place(x,extra-ex[t],R-1,e,t);na--;}}
int main(int c,char**v){N=atoi(v[1]);D=atoi(v[2]);M=atoi(v[3]);long mod=atol(v[5]),res=atol(v[6]);dump=c>7;R0=D-2;X0=M-N-R0;ne=3*N/2;if(X0<0||X0%2){puts("bad row");return 1;}init();
 FILE*f=fopen(v[4],"rb");vector<unsigned char> b(2*ne);long id=0;while(fread(b.data(),1,2*ne,f)==(size_t)2*ne){if(id++%mod!=res)continue;nJ++;int d[40]={};for(int i=0;i<ne;i++){int x=b[2*i],y=b[2*i+1];eu[i]=x;ev[i]=y;nb[x][d[x]]=y;ei[x][d[x]++]=i;nb[y][d[y]]=x;ei[y][d[y]++]=i;}
  uvx=-1;allcyc(N);vector<C> ALL=cyc;for(uvx=0;uvx<ne;uvx++){cyc.clear();for(auto&k:ALL)if(!(k.e>>uvx&1))cyc.push_back(k);cs.clear();for(auto&k:cyc)if(cs.size()<Q)cs.push_back(k);nq=cs.size();for(int x=0;x<N;x++){vc[x].clear();for(int i=0;i<nq;i++)if(cs[i].v>>x&1)vc[x].push_back(i);}und=((U)1<<N)-1;und&=~(U(1)<<eu[uvx])&~(U(1)<<ev[uvx]);for(int i=0;i<N;i++)typ[i]=-1;typ[eu[uvx]]=typ[ev[uvx]]=0;na=0;place(0,X0,R0,0,2);}}
 printf("TMPL N=%d D=%d m=%d COMPLETE templates=%ld nodes=%ld survivors=%ld mod=%ld res=%ld\n",N,D,M,nJ,nodes,sol,mod,res);}
