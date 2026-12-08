// C319 exact adversary DP WITH DOUBLE TRANSITS (profile = singles + doubles; root score = max over singles).
// Input from dump_C319_forks2.py. Derived from check_C319_exact.cpp (C++ port of check_C319_exact_adversary.py). Usage: ./a d depth < forks.txt
#include <vector>
#include <map>
#include <set>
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
int d,np; vector<vector<int>> pp; // permutation action on pair indices
int NTg; vector<P> views(const P&p){vector<P> r; for(auto&q:pp){P v(NTg);for(int k=0;k<NTg;k++)v[k]=p[q[k]];r.push_back(v);} return r;}
int main(int argc,char**argv){ d=atoi(argv[1]); int depth=atoi(argv[2]);
 vector<pair<int,int>> prs; map<pair<int,int>,int> pid; for(int a=0;a<d;a++)for(int b=a+1;b<d;b++){pid[{a,b}]=prs.size();prs.push_back({a,b});} np=prs.size();
 int nq; vector<pair<int,int>> dbl; map<pair<int,int>,int> did;
 for(int i=0;i<np;i++)for(int j=i+1;j<np;j++){auto&p=prs[i];auto&q=prs[j]; if(p.first==q.first||p.first==q.second||p.second==q.first||p.second==q.second)continue; did[{i,j}]=np+dbl.size(); dbl.push_back({i,j});}
 nq=dbl.size(); int NT=np+nq; NTg=NT;
 vector<int> pi(d); iota(pi.begin(),pi.end(),0); do{vector<int> q(NT);for(int k=0;k<np;k++){int a=pi[prs[k].first],b=pi[prs[k].second];q[k]=pid[{min(a,b),max(a,b)}];}
   for(int k=0;k<nq;k++){int x=q[dbl[k].first],y=q[dbl[k].second]; q[np+k]=did[{min(x,y),max(x,y)}];} pp.push_back(q);}while(next_permutation(pi.begin(),pi.end()));
 int nf,n2,n3; cin>>nf>>n2>>n3; vector<vector<vector<pair<int,int>>>> F(nf,vector<vector<pair<int,int>>>(NT));
 for(auto&f:F)for(auto&o:f){int m;cin>>m;o.resize(m);for(auto&x:o)cin>>x.first>>x.second;}
 // prune forks: f dominated if for every pair, f's option set contains g's (more routes => more reach)
 for(auto&f:F)for(auto&o:f){sort(o.begin(),o.end());o.erase(unique(o.begin(),o.end()),o.end());}
 sort(F.begin(),F.end()); F.erase(unique(F.begin(),F.end()),F.end());
 {vector<char> dead(F.size(),0); for(size_t i=0;i<F.size();i++)for(size_t j=0;j<F.size()&&!dead[i];j++){ if(i==j||dead[j])continue; bool sup=true;
   for(int k=0;k<NT&&sup;k++) sup=includes(F[i][k].begin(),F[i][k].end(),F[j][k].begin(),F[j][k].end()); if(sup)dead[i]=1;}
  vector<vector<vector<pair<int,int>>>> G; for(size_t i=0;i<F.size();i++)if(!dead[i])G.push_back(F[i]); F=G;}
 fprintf(stderr,"forks after pruning: %zu\n",F.size());
 vector<P> S={P(NT,1)};
 for(int h=1;h<=depth;h++){ vector<P> V; for(auto&p:S)for(auto&v:views(p))V.push_back(v);
  sort(V.begin(),V.end()); V.erase(unique(V.begin(),V.end()),V.end());
  {vector<P> m; for(auto&v:V){bool dom=false;for(auto&u:V){if(u==v)continue;bool le=true;for(int i=0;i<NT;i++)if(u[i]>v[i]){le=false;break;} if(le){dom=true;break;}} if(!dom)m.push_back(v);} V=m;}
  set<P> nw; mutex mu; int nt=thread::hardware_concurrency(); vector<thread> th;
  for(int t=0;t<nt;t++)th.emplace_back([&,t]{ vector<P> loc; P r(NT);
   auto le=[&](const P&u,const P&v){for(int i=0;i<NT;i++)if(u[i]>v[i])return false;return true;};
   for(size_t fi=t;fi<F.size();fi+=nt){auto&f=F[fi]; for(auto&vx:V)for(auto&vy:V){ for(int k=0;k<NT;k++){long long b=0;for(auto&[a,c]:f[k]){long long s=(a>=0?vx[a]:0)+(c>=0?vy[c]:0);if(s>b)b=s;} r[k]=b;}
     // running Pareto-minimal set (pointwise); views handled in the global reduce
     bool dom=false; for(auto&u:loc)if(le(u,r)){dom=true;break;} if(dom)continue;
     loc.erase(remove_if(loc.begin(),loc.end(),[&](const P&u){return le(r,u);}),loc.end()); loc.push_back(r);}}
   lock_guard<mutex> g(mu); nw.insert(loc.begin(),loc.end());});
  for(auto&x:th)x.join();
  // Pareto-minimal over all views, then one rep per orbit
  vector<P> all; for(auto&p:nw)for(auto&v:views(p))all.push_back(v); sort(all.begin(),all.end()); all.erase(unique(all.begin(),all.end()),all.end());
  sort(all.begin(),all.end(),[](const P&a,const P&b){return accumulate(a.begin(),a.end(),0LL)<accumulate(b.begin(),b.end(),0LL);});
  vector<P> keep; for(auto&v:all){bool dom=false;for(auto&k:keep){bool le=true;for(int i=0;i<NT;i++)if(k[i]>v[i]){le=false;break;} if(le){dom=true;break;}} if(!dom)keep.push_back(v);}
  map<P,P> reps; for(auto&v:keep){auto vs=views(v);reps.emplace(*min_element(vs.begin(),vs.end()),v);}
  S.clear(); for(auto&[k,v]:reps)S.push_back(v);
  long long w=LLONG_MAX; for(auto&p:S)w=min(w,*max_element(p.begin(),p.begin()+np));
  if(getenv("SHOW"))for(auto&p:S){printf("   [");for(auto x:p)printf(" %lld",x);printf(" ] max %lld\n",*max_element(p.begin(),p.end()));}
  printf("h=%d |S|=%zu worst %lld/%lld exp %.3f\n",h,S.size(),w,1LL<<h,log2((double)w)/h); fflush(stdout);}
}
