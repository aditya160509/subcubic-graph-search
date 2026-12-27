// All connected graphs with degrees 2 and 3, m points, D points of degree 2, that have a valid marking (marked point = triangle; prune.cpp).
// Built from cycles by two steps, keeping only one graph per isomorphism class (nauty) and only clean ones:
//   E: a new path with k >= 1 inner points between two points of degree 2:            (m,D) -> (m+k, D+k-2)
//   L: a path with j >= 0 inner points from a point of degree 2 to a new cycle of c points: (m,D) -> (m+j+c, D+j+c-2)
// Both keep or raise m+D. So for a target with m+D = S only lists with m+D <= S are needed. Every subgraph of a clean graph is clean.
// usage: diag S Dmin M [seconds] [out m D file]
#define MAXN WORDSIZE
#define WORDSIZE 32
#include "nauty.h"
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <ctime>
#include <vector>
#include <map>
#include <unordered_set>
#include <algorithm>
using namespace std;
extern "C" int markprune(unsigned*,int,int);
struct G{ unsigned char a[32][3]; }; // neighbours, 255 = none
struct K{uint64_t x,y;bool operator==(const K&o)const{return x==o.x&&y==o.y;}}; struct H{size_t operator()(const K&k)const{return k.x;}};
struct Lst{ unordered_set<K,H> seen; vector<G> v; };
static map<pair<int,int>,Lst> L; static long tested=0,isos=0; static int S,Dmin,M; static double lim=1e9; static bool stop=false;
static void add(const G&h,int n){ // canonical form first, then clean test
  int D=0; graph g[32],cg[32]; EMPTYGRAPH(g,1,n);
  for(int i=0;i<n;i++){int d=0;for(int k=0;k<3;k++)if(h.a[i][k]!=255){d++;ADDELEMENT(GRAPHROW(g,i,1),h.a[i][k]);}D+=3-d;}
  static DEFAULTOPTIONS_GRAPH(op); statsblk st; int lab[32],ptn[32],orb[32]; op.getcanon=TRUE; op.defaultptn=TRUE;
  densenauty(g,lab,ptn,orb,&op,&st,1,n,cg); isos++;
  K k={0x9E3779B97F4A7C15ull^n,0xC2B2AE3D27D4EB4Full}; for(int i=0;i<n;i++){k.x=(k.x^cg[i])*0xff51afd7ed558ccdull;k.x^=k.x>>32;k.y=(k.y+cg[i])*0xc4ceb9fe1a85ec53ull;k.y^=k.y>>29;}
  Lst&l=L[{n,D}]; if(!l.seen.insert(k).second)return; tested++;
  unsigned q[32];for(int i=0;i<n;i++)q[i]=g[i]; if(markprune(q,n,n))return; l.v.push_back(h);
}
static void con(G&h,int x,int y){for(int k=0;k<3;k++)if(h.a[x][k]==255){h.a[x][k]=y;break;}for(int k=0;k<3;k++)if(h.a[y][k]==255){h.a[y][k]=x;break;}}
int main(int c,char**v){S=atoi(v[1]);Dmin=atoi(v[2]);M=atoi(v[3]);if(c>4)lim=atof(v[4]);
  for(int n=3;n<=M&&2*n<=S;n++){G h;memset(&h,255,sizeof h);for(int i=0;i<n;i++)con(h,i,(i+1)%n);add(h,n);}
  for(int n=3;n<=M;n++)for(int D=n;D>=Dmin;D--){ auto it=L.find({n,D}); if(it==L.end())continue; it->second.seen.clear(); vector<G>&V=it->second.v; if(V.empty())continue; 
    double t0=(double)clock()/CLOCKS_PER_SEC;
    for(size_t z=0;z<V.size()&&!stop;z++){ G b=V[z]; vector<int>o;for(int i=0;i<n;i++)if(b.a[i][2]==255)o.push_back(i);
      if((double)clock()/CLOCKS_PER_SEC>lim){stop=true;break;}
      for(int k=1;n+k<=M;k++){int D2=D+k-2;if(D2<Dmin)continue;if(n+k+D2>S)break; for(size_t i=0;i<o.size();i++)for(size_t j=i+1;j<o.size();j++){G h=b;int p=o[i];for(int q=0;q<k;q++){con(h,p,n+q);p=n+q;}con(h,p,o[j]);add(h,n+k);}}
      for(int j=0;n+j+3<=M;j++)for(int cc=3;n+j+cc<=M;cc++){int D2=D+j+cc-2;if(D2<Dmin)continue;if(n+j+cc+D2>S)break;for(int x:o){G h=b;int p=x;for(int q=0;q<j;q++){con(h,p,n+q);p=n+q;}int f=n+j;con(h,p,f);for(int q=0;q<cc;q++)con(h,f+q,f+(q+1)%cc);add(h,n+j+cc);}}
    }
    printf("m=%d D=%d clean=%zu  t=%.1f\n",n,D,V.size(),(double)clock()/CLOCKS_PER_SEC);fflush(stdout);
    if(stop){puts("TIME LIMIT, not complete");return 2;} if(!(c>7&&atoi(v[5])==n&&atoi(v[6])==D)){vector<G>().swap(V);} }
  printf("COMPLETE S=%d Dmin=%d M=%d canonical forms %ld, clean tests %ld, cpu %.1f\n",S,Dmin,M,isos,tested,(double)clock()/CLOCKS_PER_SEC);}
