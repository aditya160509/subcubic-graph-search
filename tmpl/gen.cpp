#define MAXN 32
#include "nauty.h"
#include <vector>
#include <string>
#include <unordered_set>
#include <cstdio>
#include <cstdlib>
using namespace std; typedef vector<pair<int,int>> E;
static string canon(const E&e,int n){static DEFAULTOPTIONS_GRAPH(o);static int lab[MAXN],ptn[MAXN],orb[MAXN];statsblk st;static graph g[MAXN],h[MAXN];o.getcanon=TRUE;
 EMPTYGRAPH(g,1,n);for(auto&x:e)ADDONEEDGE(g,x.first,x.second,1);densenauty(g,lab,ptn,orb,&o,&st,1,n,h);
 string s;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(ISELEMENT(GRAPHROW(h,i,1),j))s+=(char)i,s+=(char)j;return s;}
static E dec(const string&s){E e;for(size_t i=0;i<s.size();i+=2)e.push_back({s[i],s[i+1]});return e;}
int main(int c,char**v){int N=atoi(v[1]);unordered_set<string> cur,nx;E k,q;for(int i=0;i<3;i++)for(int j=3;j<6;j++)k.push_back({i,j});for(int i=0;i<8;i++)for(int b=1;b<8;b*=2)if(i<(i^b))q.push_back({i,i^b});
 cur.insert(canon(k,6));for(int n=6;;n+=2){if(n==8)cur.insert(canon(q,8));fprintf(stderr,"N=%d graphs=%zu\n",n,cur.size());if(n==N)break;nx.clear();
  for(auto&s:cur){E e=dec(s);for(size_t a=0;a<e.size();a++)for(size_t b=a+1;b<e.size();b++){auto x=e[a],y=e[b];if(x.first==y.first||x.first==y.second||x.second==y.first||x.second==y.second)continue;
   E f=e;f[a]={x.first,n};f.push_back({n,x.second});f[b]={y.first,n+1};f.push_back({n+1,y.second});f.push_back({n,n+1});nx.insert(canon(f,n+2));}}
  cur.swap(nx);}
 FILE*o=fopen(v[2],"wb");for(auto&s:cur)fwrite(s.data(),1,s.size(),o);fclose(o);}
