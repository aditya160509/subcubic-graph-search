// PIECE2RING: terminals 0,1 (ports). Zero = dyadic-free piece whose 2-copy ring (P+P power-free) has e=2e_piece+16 >0 when piece cost<=7.
// 64-bit version of subcubic-graph-search/marked/core_ann.cpp (m<=63), lengths to 128. LAW-W failure iff e=m-8(D-2)>0.
// Contracted graphs: order m, D vertices of degree 2, rest degree 3, simple connected bridgeless; marked vertices stand for triangles.
// A cycle with l vertices, i of them marked, gives all lengths l+i..l+2i. Cost = number of cycles hitting 4,8,16,32,64 (+ penalty for bridges).
// args: m D seconds seed. Prints each new zero (graph masks, marks).
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long U;typedef unsigned long long ull;
int m;U A[64];U mk;bool bad[140][70];static int cost;static int lim;
static int root;static U vis;static unsigned __int128 PP;static void tp(int v,int l,int i){if(v==1){for(int x=l+i;x<=l+2*i&&x<128;x++)PP|=(unsigned __int128)1<<x;return;}U y=A[v]&~vis;while(y){int w=__builtin_ctzll(y);y&=y-1;vis|=1ull<<w;tp(w,l+1,i+(w!=1&&(mk>>w&1)));vis&=~(1ull<<w);}}
static void go(int v,int l,int i){U y=A[v]&~vis;if((A[v]>>root&1)&&l>2&&bad[l][i])cost++;if(cost>lim)return;y&=~((2ull<<root)-1);while(y){int w=__builtin_ctzll(y);y&=y-1;vis|=1ull<<w;go(w,l+1,i+(mk>>w&1));vis&=~(1ull<<w);if(cost>lim)return;}}
static bool conn(int a=-1,int b=-1){U s=1,f=1;while(f){int v=__builtin_ctzll(f);f&=f-1;U x=A[v];if(v==a)x&=~(1ull<<b);if(v==b)x&=~(1ull<<a);x&=~s;s|=x;f|=x;}return s==(m==64?~0ull:(1ull<<m)-1);}
static int eval(int L){lim=2*L+1;cost=0;if(!conn())return 1<<20;for(int a=0;a<m;a++)for(U y=A[a]>>a;y;y&=y-1){int b=a+__builtin_ctzll(y);if(b>a&&!conn(a,b))cost+=6;}/* each cycle is met twice */for(root=0;root<m;root++){vis=1ull<<root;go(root,1,mk>>root&1);if(cost>lim)break;}mk&=~3ull;PP=0;vis=1;tp(0,1,0);for(int a=0;a<128;a++)if(PP>>a&1)for(int b=a;b<128;b++)if(PP>>b&1){int t=a+b;if(t==2||(t>=4&&(t&(t-1))==0))cost+=2;}if((A[0]>>1)&1)cost+=50;return cost;}
int main(int c,char**v){m=atoi(v[1]);int D=atoi(v[2]);double T=atof(v[3]);mt19937_64 r(atoll(v[4]));for(int l=3;l<140;l++)for(int i=0;i<70;i++)for(int p=4;p<=128;p*=2)if(l+i<=p&&p<=l+2*i)bad[l][i]=1;for(int p=4;p<=128;p*=2)bad[p][0]=1;bad[3][0]=1;/* an unmarked triangle must be contracted first */
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};int best=1<<20;long it=0,zero=0;set<vector<U>>seen;
 while(el()<T){ // random start
  vector<int>pt;for(;;){pt.clear();for(int i=0;i<m;i++)for(int k=0;k<(i<D?2:3);k++)pt.push_back(i);shuffle(pt.begin(),pt.end(),r);memset(A,0,sizeof A);bool ok=1;for(size_t i=0;i<pt.size()&&ok;i+=2){int a=pt[i],b=pt[i+1];if(a==b||(A[a]>>b&1))ok=0;A[a]|=1ull<<b;A[b]|=1ull<<a;}if(ok)break;}
  mk=0;for(int i=0;i<m;i++)if(r()%4==0)mk|=1ull<<i;int cur=eval(1<<18);double T0=c>5?atof(v[5]):3.0,T1=c>6?atof(v[6]):0.35;long N=c>7?atol(v[7]):250000;for(long k=0;k<N&&el()<T;k++){it++;double te=T0*pow(T1/T0,(double)k/N);double u=(r()>>11)*0x1p-53;int thr=cur+(int)(-te*log(u+1e-300)*2);U sv[4];int a=0,b=0,x=0,y=0;U om=mk;bool sw=r()%3;
   if(sw){size_t E=pt.size()/2;size_t i=r()%E,j=r()%E;if(i==j)continue;if(r()&1)swap(pt[2*j],pt[2*j+1]);a=pt[2*i];b=pt[2*i+1];x=pt[2*j];y=pt[2*j+1];if(a==x||a==y||b==x||b==y||(A[a]>>y&1)||(A[x]>>b&1))continue;sv[0]=A[a];sv[1]=A[b];sv[2]=A[x];sv[3]=A[y];A[a]^=1ull<<b|1ull<<y;A[b]^=1ull<<a|1ull<<x;A[x]^=1ull<<y|1ull<<b;A[y]^=1ull<<x|1ull<<a;int n=eval(thr);if(n<=thr){cur=n;pt[2*i+1]=y;pt[2*j+1]=b;}else{A[a]=sv[0];A[b]=sv[1];A[x]=sv[2];A[y]=sv[3];}}
   else{mk^=1ull<<(r()%m);if(r()%3==0)mk^=1ull<<(r()%m);int n=eval(thr);if(n<=thr)cur=n;else mk=om;}
   if(cur<best)best=cur;if(cur==0){vector<U>q(A,A+m);q.push_back(mk);if(seen.insert(q).second){zero++;if(zero<=20){printf("ZERO m=%d D=%d e=%d marks %llu :",m,D,m-8*(D-2),mk);for(int i=0;i<m;i++)printf(" %llu",A[i]);puts("");fflush(stdout);}}break;}}}
 printf("END m=%d D=%d e=%d iterations %ld best %d zeros %ld\n",m,D,m-8*(D-2),it,best/2,zero);}
