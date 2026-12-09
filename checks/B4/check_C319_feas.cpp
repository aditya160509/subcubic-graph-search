// FEASIBILITY-AWARE version (R4 review fix R4-1): impossible transit = -1, routes needing it are skipped.
// C319 exact double-transit DP, ONE level per call, sharded over forks (for multi-job GitHub runs).
// Same semantics as check_C319_exact2.cpp (singles + doubles; worst = min over profiles of max over singles).
//   step:  ./a d step  < forks.txt   env INIT=prev.S (omit for h=1), SHARD=i NSHARD=K, OUT=file
//          computes level h0+1 using only forks fi%K==i, writes reduced profiles to OUT.
//   merge: ./a d merge OUT f1 f2 ...   unions shard outputs, re-reduces, prints the h line, writes OUT.
// Exactness: reduce = view closure + Pareto-min + orbit reps; reduce(union of reduces) = reduce(union).
#include <vector>
#include <map>
#include <string>
#include <algorithm>
#include <numeric>
#include <iostream>
#include <cstdio>
#include <cmath>
#include <climits>
#include <cstdlib>
#include <thread>
#include <mutex>
using namespace std; typedef vector<long long> P;
int d,np,NT; vector<vector<int>> pp;
vector<P> views(const P&p){vector<P> r; for(auto&q:pp){P v(NT);for(int k=0;k<NT;k++)v[k]=p[q[k]];r.push_back(v);} return r;}
static bool le(const P&u,const P&v){for(int i=0;i<NT;i++)if(u[i]>v[i])return false;return true;}
vector<P> reduce(const vector<P>&nw){
  vector<P> all; for(auto&p:nw)for(auto&v:views(p))all.push_back(v); sort(all.begin(),all.end()); all.erase(unique(all.begin(),all.end()),all.end());
  sort(all.begin(),all.end(),[](const P&a,const P&b){return accumulate(a.begin(),a.end(),0LL)<accumulate(b.begin(),b.end(),0LL);});
  vector<P> keep; for(auto&v:all){bool dom=false;for(auto&k:keep)if(le(k,v)){dom=true;break;} if(!dom)keep.push_back(v);}
  map<P,P> reps; for(auto&v:keep){auto vs=views(v);reps.emplace(*min_element(vs.begin(),vs.end()),v);}
  vector<P> S; for(auto&[k,v]:reps)S.push_back(v); return S;}
int readS(const char*fn,vector<P>&S){FILE*f=fopen(fn,"r"); int h,n; if(!f||fscanf(f,"%d %d",&h,&n)!=2){fprintf(stderr,"bad %s\n",fn);exit(1);}
  for(int j=0;j<n;j++){P p(NT);for(auto&x:p)if(fscanf(f,"%lld",&x)!=1)exit(1);S.push_back(p);} fclose(f); return h;}
void writeS(const char*fn,int h,const vector<P>&S){FILE*f=fopen(fn,"w"); fprintf(f,"%d %zu\n",h,S.size()); for(auto&p:S){for(auto x:p)fprintf(f,"%lld ",x);fprintf(f,"\n");} fclose(f);}
void report(int h,const vector<P>&S){ long long w=LLONG_MAX; for(auto&p:S)w=min(w,*max_element(p.begin(),p.begin()+np));
  printf("h=%d |S|=%zu worst %lld/%lld exp %.3f\n",h,S.size(),w,1LL<<h,log2((double)w)/h); fflush(stdout);}
int main(int argc,char**argv){ d=atoi(argv[1]); string mode=argv[2];
 vector<pair<int,int>> prs; map<pair<int,int>,int> pid; for(int a=0;a<d;a++)for(int b=a+1;b<d;b++){pid[{a,b}]=prs.size();prs.push_back({a,b});} np=prs.size();
 vector<pair<int,int>> dbl; map<pair<int,int>,int> did;
 for(int i=0;i<np;i++)for(int j=i+1;j<np;j++){auto&p=prs[i];auto&q=prs[j]; if(p.first==q.first||p.first==q.second||p.second==q.first||p.second==q.second)continue; did[{i,j}]=np+dbl.size(); dbl.push_back({i,j});}
 int nq=dbl.size(); NT=np+nq;
 vector<int> pi(d); iota(pi.begin(),pi.end(),0); do{vector<int> q(NT);for(int k=0;k<np;k++){int a=pi[prs[k].first],b=pi[prs[k].second];q[k]=pid[{min(a,b),max(a,b)}];}
   for(int k=0;k<nq;k++){int x=q[dbl[k].first],y=q[dbl[k].second]; q[np+k]=did[{min(x,y),max(x,y)}];} pp.push_back(q);}while(next_permutation(pi.begin(),pi.end()));
 if(mode=="merge"){ vector<P> U; int h=0; for(int i=4;i<argc;i++) h=readS(argv[i],U); auto S=reduce(U); report(h,S); writeS(argv[3],h,S); return 0;}
 int nf,n2,n3; cin>>nf>>n2>>n3; vector<vector<vector<pair<int,int>>>> F(nf,vector<vector<pair<int,int>>>(NT));
 for(auto&f:F)for(auto&o:f){int m;cin>>m;o.resize(m);for(auto&x:o)cin>>x.first>>x.second;}
 for(auto&f:F)for(auto&o:f){sort(o.begin(),o.end());o.erase(unique(o.begin(),o.end()),o.end());}
 sort(F.begin(),F.end()); F.erase(unique(F.begin(),F.end()),F.end());
 {vector<char> dead(F.size(),0); for(size_t i=0;i<F.size();i++)for(size_t j=0;j<F.size()&&!dead[i];j++){ if(i==j||dead[j])continue; bool sup=true;
   for(int k=0;k<NT&&sup;k++) sup=includes(F[i][k].begin(),F[i][k].end(),F[j][k].begin(),F[j][k].end()); if(sup)dead[i]=1;}
  vector<vector<vector<pair<int,int>>>> G; for(size_t i=0;i<F.size();i++)if(!dead[i])G.push_back(F[i]); F=G;}
 int sh=getenv("SHARD")?atoi(getenv("SHARD")):0, K=getenv("NSHARD")?atoi(getenv("NSHARD")):1;
 vector<int> mine; for(int i=sh;i<(int)F.size();i+=K) mine.push_back(i);
 fprintf(stderr,"forks after pruning: %zu, shard %d/%d has %zu\n",F.size(),sh,K,mine.size());
 vector<P> S={P(NT,1)}; int h0=0; if(getenv("INIT")){S.clear(); h0=readS(getenv("INIT"),S);} int h=h0+1;
 vector<P> V; for(auto&p:S)for(auto&v:views(p))V.push_back(v); sort(V.begin(),V.end()); V.erase(unique(V.begin(),V.end()),V.end());
 {vector<P> m; for(auto&v:V){bool dom=false;for(auto&u:V){if(u!=v&&le(u,v)){dom=true;break;}} if(!dom)m.push_back(v);} V=m;}
 vector<P> nw; mutex mu; int nt=max(1u,thread::hardware_concurrency()); vector<thread> th;
 for(int t=0;t<nt;t++)th.emplace_back([&,t]{ vector<P> loc; P r(NT);
  for(size_t mi=t;mi<mine.size();mi+=nt){auto&f=F[mine[mi]]; for(auto&vx:V)for(auto&vy:V){ for(int k=0;k<NT;k++){long long b=-1;for(auto&[a,c]:f[k]){if((a>=0&&vx[a]<0)||(c>=0&&vy[c]<0))continue;long long s=(a>=0?vx[a]:0)+(c>=0?vy[c]:0);if(s>b)b=s;} r[k]=b;}
    bool dom=false; for(auto&u:loc)if(le(u,r)){dom=true;break;} if(dom)continue;
    loc.erase(remove_if(loc.begin(),loc.end(),[&](const P&u){return le(r,u);}),loc.end()); loc.push_back(r);}}
  lock_guard<mutex> g(mu); nw.insert(nw.end(),loc.begin(),loc.end());});
 for(auto&x:th)x.join();
 auto R=reduce(nw); report(h,R); writeS(getenv("OUT")?getenv("OUT"):"S.out",h,R);
}
