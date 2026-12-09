// Random simple graphs, min degree 3, degrees 3/4/5 (prob p4,p5), connected, girth>=5. Prints graph6.
// usage: mixgen n count seed p4 p5
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <random>
#include <algorithm>
#include <string>
using namespace std;
int main(int c,char**v){int n=atoi(v[1]),cnt=atoi(v[2]);mt19937 rng(atoi(v[3]));double p4=atof(v[4]),p5=atof(v[5]);
 uniform_real_distribution<double> U(0,1); int got=0;
 while(got<cnt){ vector<int> d(n); int s=0; for(int&x:d){double r=U(rng); x=r<p5?5:r<p5+p4?4:3; s+=x;} if(s&1){d[0]++;}
  vector<int> st; for(int i=0;i<n;i++) for(int k=0;k<d[i];k++) st.push_back(i); shuffle(st.begin(),st.end(),rng);
  vector<vector<int>> a(n); bool ok=true;
  for(size_t i=0;i<st.size()&&ok;i+=2){int x=st[i],y=st[i+1]; if(x==y||find(a[x].begin(),a[x].end(),y)!=a[x].end()) ok=false; else {a[x].push_back(y);a[y].push_back(x);}}
  if(!ok) continue;
  for(int r=0;r<n&&ok;r++){ vector<int> dist(n,-1),par(n,-1); dist[r]=0; vector<int> q{r};
   for(size_t h=0;h<q.size()&&ok;h++){int x=q[h]; if(dist[x]>=2) break; for(int y:a[x]){ if(y==par[x]) continue; if(dist[y]<0){dist[y]=dist[x]+1;par[y]=x;q.push_back(y);} else ok=false; }}
   if(ok && r==0 && (int)q.size()>0){} }
  if(!ok) continue; // shortcut: BFS to depth 2 per vertex catches every 3- and 4-cycle (a cross edge within radius 2)
  { vector<int> seen(n,0); vector<int> q{0}; seen[0]=1; for(size_t h=0;h<q.size();h++) for(int y:a[q[h]]) if(!seen[y]){seen[y]=1;q.push_back(y);} if((int)q.size()!=n) continue; }
  string g(1,char(63+n)); int k=0,byte=0; for(int j=1;j<n;j++) for(int i=0;i<j;i++){ bool e=find(a[i].begin(),a[i].end(),j)!=a[i].end(); byte=byte*2+e; if(++k%6==0){g+=char(63+byte);byte=0;} }
  if(k%6){byte<<=6-k%6; g+=char(63+byte);} puts(g.c_str()); got++; } }
