#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <algorithm>
#include <cstdint>
using namespace std; typedef uint64_t U;
#ifndef Q
#define Q 320
#endif
#ifndef SH
#define SH 1
#endif
int N,ne,eu[64],ev[64],nb[40][3],ei[40][3];struct C{U v,e;int L;};static vector<C> all;static int nq;static vector<int> vc[40];
static unsigned char S[40][40][40];struct M{U e,v;};static vector<M> cores;static long nodes,calls;static int col[40];static U AF,AW;
static bool bad(int L,int t){for(int q=4;q<=128;q*=2)if(L+t<=q&&q<=L+2*t)return 1;return 0;}
struct W{unsigned char t[Q],k[Q],s[Q];};
static bool dead(const C&c){return (c.e&AF)||(c.v&AW);} // cycle touches an item
static bool full(U und,M&r){nodes++;for(auto&c:all){if(dead(c))continue;int t=0;for(U w=c.v&~und;w;w&=w-1)t+=col[__builtin_ctzll(w)];if(!S[c.L][t][__builtin_popcountll(c.v&und)]){r={c.e,c.v};return 0;}}
 if(!und)return 1;int x=__builtin_ctzll(und);r={0,0};for(int c=0;c<2;c++){M a;col[x]=c;if(full(und&~(U(1)<<x),a))return 1;if(!(a.v>>x&1)){r=a;return 0;}r.e|=a.e;r.v|=a.v;}return 0;}
static bool color(U und,const W&w,M&r){nodes++;unsigned char m=200;for(int i=0;i<Q;i++)m=min(m,w.s[i]);if(m==200)return full(und,r);
 int b=0;while(w.s[b]!=m)b++;if(m==0){r={all[b].e,all[b].v};return 0;}
 int x=__builtin_ctzll(all[b].v&und);U u2=und&~(U(1)<<x);r={0,0};
 for(int c=0;c<2;c++){col[x]=c;W n=w;int d=-1;for(int i:vc[x])if(!dead(all[i])){n.k[i]--;n.t[i]+=c;if(!(n.s[i]=S[all[i].L][n.t[i]][n.k[i]])){d=i;break;}}
  M a;if(d>=0)a={all[d].e,all[d].v};else if(color(u2,n,a))return 1;if(!(a.v>>x&1)){r=a;return 0;}r.e|=a.e;r.v|=a.v;}return 0;}
static W w0;
static bool search(U F,U Z,int ke,int kv,U ae,U av){ // is there an item set containing F,Z, using further allowed edges ae, vertices av?
 const M*b=0;int bn=999;for(auto&c:cores)if(!(c.e&F)&&!(c.v&Z)){int n=(ke?__builtin_popcountll(c.e&ae):0)+(kv?__builtin_popcountll(c.v&av):0);if(n<bn){bn=n,b=&c;if(!n)return 0;}}
 M h;if(b)h=*b;else{calls++;AF=F;AW=Z;W w=w0;for(int i=0;i<nq;i++)if(dead(all[i]))w.s[i]=200;if(color(((U(1)<<N)-1)&~Z,w,h))return 1;
  // shrink the reason: also forbid one more edge; if it is still impossible, the new reason does not need that edge
  U G=F;for(U z=h.e&ae;z&&ke>=SH;z&=z-1){int e=__builtin_ctzll(z);if(!(h.e>>e&1))continue;AF=G|U(1)<<e;AW=Z;W n=w;for(int i=0;i<nq;i++)if(dead(all[i]))n.s[i]=200;M a;if(!color(((U(1)<<N)-1)&~Z,n,a)){h=a;G=AF;}}
  cores.push_back(h);}
 if(ke)for(U z=h.e&ae;z;z&=z-1){int e=__builtin_ctzll(z);ae&=~(U(1)<<e);if(search(F|U(1)<<e,Z,ke-1,kv,ae,av))return 1;}
 if(kv)for(U z=h.v&av;z;z&=z-1){int x=__builtin_ctzll(z);av&=~(U(1)<<x);if(search(F,Z|U(1)<<x,ke,kv-1,ae,av))return 1;}
 return 0;}
static void allcyc(){all.clear();struct T{int x;U v,e;int L,f;};static vector<T> s;for(int r=0;r<N;r++){s.push_back({r,U(1)<<r,0,0,-1});while(!s.empty()){T t=s.back();s.pop_back();for(int i=0;i<3;i++){int y=nb[t.x][i],e=ei[t.x][i];if(t.e>>e&1)continue;
  if(y==r){if(t.L>=2&&t.f<e)all.push_back({t.v,t.e|U(1)<<e,t.L+1});continue;}if(y<r||t.v>>y&1)continue;s.push_back({y,t.v|U(1)<<y,t.e|U(1)<<e,t.L+1,t.L?t.f:e});}}}
 sort(all.begin(),all.end(),[](const C&a,const C&b){return a.L<b.L;});}
int main(int c,char**v){N=atoi(v[1]);int KE=atoi(v[2]),KV=atoi(v[3]);long mod=atol(v[5]),res=atol(v[6]);ne=3*N/2;FILE*o=c>7?fopen(v[7],"wb"):0;
 for(int L=0;L<40;L++)for(int t=0;t<40;t++)for(int k=0;k<40;k++){int g=0;for(int j=0;j<=k;j++)g+=!bad(L,t+j);S[L][t][k]=g==0?0:g==k+1?200:1+k;}
 FILE*f=fopen(v[4],"rb");vector<unsigned char> b(2*ne);long id=0,nJ=0,yes=0,nc=0;while(fread(b.data(),1,2*ne,f)==(size_t)2*ne){if(id++%mod!=res)continue;nJ++;int d[40]={};
  for(int i=0;i<ne;i++){int x=b[2*i],y=b[2*i+1];eu[i]=x;ev[i]=y;nb[x][d[x]]=y;ei[x][d[x]++]=i;nb[y][d[y]]=x;ei[y][d[y]++]=i;}
  allcyc();nq=min<int>(Q,all.size());for(auto&z:vc)z.clear();memset(&w0,200,sizeof w0);
  for(int i=0;i<nq;i++){w0.t[i]=0;w0.k[i]=all[i].L;w0.s[i]=S[all[i].L][0][all[i].L];for(int x=0;x<N;x++)if(all[i].v>>x&1)vc[x].push_back(i);}
  cores.clear();cores.reserve(1<<16);if(search(0,0,KE,KV,(U(1)<<ne)-1,(U(1)<<N)-1)){yes++;if(o)fwrite(b.data(),1,2*ne,o);}nc+=cores.size();}
 if(o)fclose(o);printf("CORE N=%d KE=%d KV=%d COMPLETE templates=%ld yes=%ld nodes=%ld cores=%ld mod=%ld res=%ld\n",N,KE,KV,nJ,yes,nodes,nc,mod,res);}
