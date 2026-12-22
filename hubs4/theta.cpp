#include <bits/stdc++.h>
using namespace std;typedef unsigned U;typedef unsigned long long ull;typedef bitset<512> M;static bool sub(const M&a,const M&b){return (a&~b).none();}
static int has3(const M&a,const M&b){for(int i=0;i<4;i++)if(a[i]&&b[3-i])return 1;return 0;}// a new triangle lowers three weights: at least 6
int n;U A[32];ull R[32],RR[32][32];void dfs(int v,U vis,int l){R[v]|=1ull<<l;for(U y=A[v]&~vis;y;y&=y-1){int w=__builtin_ctz(y);dfs(w,vis|1u<<w,l+1);}}
struct C{M m;int c,k;};struct N{ull s[3];int c;string id;};// s[0]=12,s[1]=02,s[2]=01 (opposite index)
static M add(const M&a,ull q,int sh){M m;for(;q;q&=q-1)m|=a<<(__builtin_ctzll(q)+sh);return m;}
int main(int c,char**v){const int B=96;int tl=atoi(v[1]),sh=atoi(v[2]),tot=atoi(v[3]);auto t0=chrono::steady_clock::now();string s;vector<C> P;vector<N> K;P.push_back({M(1),21,1});K.push_back({{1,1,1},21,"K1"});int id=0;map<ull,int> bp;
 while(getline(cin,s)){if(s.compare(0,3,"HIT"))continue;id++;stringstream ss(s.substr(3));ss>>n;for(int i=0;i<n;i++)ss>>A[i];int D=0,ph=0;vector<int>p;for(int i=0;i<n;i++){int d=__builtin_popcount(A[i]);D+=max(0,3-d);bool t=0;for(U y=A[i];y;y&=y-1)if(A[__builtin_ctz(y)]&A[i])t=1;ph+=d<=3?(t?1:3):-(d-4);if(d<3)p.push_back(i);}int e=24*(D-2)-ph;if(e>=B)continue;
  for(int x:p){memset(R,0,sizeof R);dfs(x,1u<<x,0);memcpy(RR[x],R,sizeof R);}
  for(size_t a=0;a<p.size();a++)for(size_t b=a+1;b<p.size();b++){ull m=RR[p[a]][p[b]];auto it=bp.find(m);if(it==bp.end()||it->second>e){bp[m]=e;P.push_back({M(m),e,1});}for(size_t d=b+1;d<p.size();d++)K.push_back({{RR[p[b]][p[d]],RR[p[a]][p[d]],m},e,"#"+to_string(id)});}}
 M bad;for(int i=0;i<9;i++)bad[1<<i]=1;
 auto red=[&](vector<C>&V){stable_sort(V.begin(),V.end(),[](const C&a,const C&b){size_t x=a.m.count(),y=b.m.count();return x!=y?x<y:a.c<b.c;});vector<C>O;for(auto&q:V){bool d=0;for(auto&o:O)if(o.c<=q.c&&sub(o.m,q.m)){d=1;break;}if(!d)O.push_back(q);}V=O;};
 red(P);sort(K.begin(),K.end(),[](const N&a,const N&b){return a.c<b.c;});vector<N> K2;for(auto&q:K){bool d=0;for(auto&o:K2){int pm[3]={0,1,2};do{if(!(o.s[0]&~q.s[pm[0]])&&!(o.s[1]&~q.s[pm[1]])&&!(o.s[2]&~q.s[pm[2]])){d=1;break;}}while(next_permutation(pm,pm+3));if(d)break;}if(!d)K2.push_back(q);}
 printf("pair pieces %zu node pieces %zu (minimal %zu)\n",P.size(),K.size(),K2.size());
 // chains: link + (piece + link)*
 vector<C> all{{M(2),0,0}},cur=all;for(int st=1;!cur.empty()&&st<=atoi(v[4]);st++){vector<C> nx;for(auto&x:cur)for(auto&q:P)if(x.c+q.c<B){M m;for(size_t i=q.m._Find_first();i<512;i=q.m._Find_next(i))m|=x.m<<(i+1);nx.push_back({m,x.c+q.c,st});}red(nx);vector<C> O;for(auto&q:nx){bool d=0;for(auto&o:all)if(o.c<=q.c&&sub(o.m,q.m)){d=1;break;}if(!d)O.push_back(q);}cur=O;all.insert(all.end(),O.begin(),O.end());printf("chain length %d new %zu\n",st,O.size());fflush(stdout);if(all.size()>40000){puts("CHAIN LIMIT");break;}}
 red(all);sort(all.begin(),all.end(),[](const C&a,const C&b){return a.c<b.c;});printf("chains %zu\n",all.size());long hits=0,pairs=0;bool full=1;size_t a=0;
 vector<array<M,3>> dummy;
 for(size_t i=0;i<K2.size()&&full;i++)for(size_t j=i;j<K2.size()&&full;j++){int kc=K2[i].c+K2[j].c;if(kc>=B||(int)((i*31+j)%tot)!=sh)continue;int pm[3]={0,1,2};do{pairs++;if(chrono::steady_clock::now()-t0>chrono::seconds(tl)){full=0;break;}
   M f[3];for(int k=0;k<3;k++){M x=add(M(1),K2[i].s[k],0);f[k]=add(x,K2[j].s[pm[k]],0);} // cycle using chains other than k
   // chain x with chain y: precompute forbidden set
   for(size_t x=0;x<all.size();x++){if(kc+all[x].c>=B)break;if(chrono::steady_clock::now()-t0>chrono::seconds(tl)){full=0;break;}M g;/* lengths y-chain must avoid with pair(x=0,y=1): f[2]+X */M s2;for(size_t q=f[2]._Find_first();q<512;q=f[2]._Find_next(q))s2|=all[x].m<<q;M fb;for(int b=2;b<=256;b*=2)for(size_t q=s2._Find_first();q<=(size_t)b;q=s2._Find_next(q))fb[b-q]=1;if(s2[1])fb[0]=1;
    M s1;for(size_t q=f[1]._Find_first();q<512;q=f[1]._Find_next(q))s1|=all[x].m<<q;M fz;for(int b=2;b<=256;b*=2)for(size_t q=s1._Find_first();q<=(size_t)b;q=s1._Find_next(q))fz[b-q]=1;
    vector<int> Z;for(size_t z=0;z<all.size();z++){if(kc+all[x].c+all[z].c>=B)break;if((all[z].m&fz).none())Z.push_back(z);}if(Z.empty())continue;
    for(size_t y=0;y<all.size();y++){if(kc+all[x].c+all[y].c+all[Z[0]].c>=B)break;if((all[y].m&fb).any())continue;M s0;for(size_t q=f[0]._Find_first();q<512;q=f[0]._Find_next(q))s0|=all[y].m<<q;for(int z:Z){int co=kc+all[x].c+all[y].c+all[z].c;if(co>=B)break;M t;for(size_t q=all[z].m._Find_first();q<512;q=all[z].m._Find_next(q))t|=s0<<q;if((t&bad).none()&&co+6*(has3(s1,all[z].m)+has3(s2,all[y].m)+(int)t[3])<B){hits++;if(hits<10)printf("BREAK cost %d nodes %s %s chains %d(%zu) %d(%zu) %d(%zu)\n",co,K2[i].id.c_str(),K2[j].id.c_str(),all[x].c,all[x].m.count(),all[y].c,all[y].m.count(),all[z].c,all[z].m.count());}}}}
  }while(next_permutation(pm,pm+3));a=i;}
 printf("node pairs tried %ld, full %d (stopped at node %zu), hits %ld\nDONE\n",pairs,full,a,hits);}
