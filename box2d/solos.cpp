// SOLO: second program. Written from the statement. No nauty, no early drops, no code of tree2.cpp or tree3.cpp.
// g++ -O3 -march=native -std=c++17 solo.cpp -o solo ;  usage: solo MODE S M [CUT PARTS PART]
//   MODE A : all clean cores, bridges allowed, steps E and L.
//   MODE B : clean bridgeless cores, step E only.
// Each core once: a child is kept if its last step is the canonical one. Canonical = longest removable chain, then the greatest colour of a stable colouring, then the least certificate of the core with that chain marked.
// Removable chains are read off the cycle space: every wire gets the set of non-tree wires whose basic cycle uses it (exact bit sets).
//   set empty = bridge;  two wires with the same set = a cut of two wires.  Mode B: a chain is removable if no wire outside it has the same set.  Mode A: not a bridge and two different ends.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <set>
#include <string>
#include <algorithm>
#include <ctime>
using namespace std; typedef uint64_t u64; typedef unsigned __int128 u128; typedef vector<u64> Marks;
const int P=48; static int S,M,CUT=0,PARTS=1,PART=0,C2=0,P2=1,Q2=0; static long counter2=0; static bool A; static long counter=0,made=0,cleanKids=0,certs=0; static long tab[P][P],tabBr[P][P];
static bool forb[P][P];                                                  // forb[l][t]: a cycle with l points, t triangles is not allowed
struct Gr{ int n; signed char nb[P][3]; unsigned char dg[P]; void wire(int a,int b){nb[a][dg[a]++]=b;nb[b][dg[b]++]=a;} };
struct Chain{ u64 pts; int len,e0,e1; u64 cyc; bool rem; };
static inline u64 mx(u64 x){x^=x>>30;x*=0xbf58476d1ce4e5b9ull;x^=x>>27;x*=0x94d049bb133111ebull;return x^(x>>31);}
// ---------- cycle space ----------
struct Space{ int par[P],ord[P],cnt,pos[P]; u64 up[P]; int nt; struct W{int a,b;u64 c;}; vector<W> w; bool bridge;
  void build(const Gr&g){ cnt=nt=0; w.clear(); memset(pos,-1,sizeof(int)*g.n); int st[P],it[P],sp=0; st[0]=0;it[0]=0;sp=1;par[0]=-1;pos[0]=0;ord[cnt++]=0; memset(up,0,8*g.n);
    while(sp){int v=st[sp-1];if(it[sp-1]==g.dg[v]){sp--;continue;}int x=g.nb[v][it[sp-1]++];if(pos[x]<0){pos[x]=cnt;ord[cnt++]=x;par[x]=v;st[sp]=x;it[sp++]=0;}else if(x!=par[v]&&pos[x]<pos[v]){u64 b=1ull<<nt++;up[v]^=b;up[x]^=b;w.push_back({v,x,b});}}
    bridge=false; for(int i=cnt-1;i>0;i--){int v=ord[i];w.push_back({v,par[v],up[v]});if(!up[v])bridge=true;up[par[v]]^=up[v];} }
  u64 of(int a,int b)const{for(auto&x:w)if((x.a==a&&x.b==b)||(x.a==b&&x.b==a))return x.c;return 0;} };
static void findChains(const Gr&g,const Space&s,vector<Chain>&c){ c.clear(); u64 done=0; for(int v=0;v<g.n;v++)if(g.dg[v]==2&&!(done>>v&1)){ Chain h;h.pts=1ull<<v;int e[2]; for(int z=0;z<2;z++){int p=v,x=g.nb[v][z];while(g.dg[x]==2&&x!=v){h.pts|=1ull<<x;int y=g.nb[x][0]==p?g.nb[x][1]:g.nb[x][0];p=x;x=y;}e[z]=x;} done|=h.pts;h.len=__builtin_popcountll(h.pts);h.e0=e[0];h.e1=e[1];h.cyc=s.of(v,g.nb[v][0]); 
    if(g.dg[e[0]]==2)h.rem=false; else if(A)h.rem=h.cyc!=0&&e[0]!=e[1]; else {h.rem=true;for(auto&x:s.w)if(x.c==h.cyc&&!(h.pts>>x.a&1)&&!(h.pts>>x.b&1)){h.rem=false;break;}} c.push_back(h);} }
// a wire joining the two ends of a chain directly has another set, so "outside the chain" = none of its points in the chain
// ---------- isomorphism ----------
static int stable(const Gr&g,u64*c){ int n=g.n,cl=0; u64 t[P],o[P]; for(;;){ for(int i=0;i<n;i++){u64 s=0;for(int z=0;z<g.dg[i];z++)s+=mx(c[g.nb[i][z]]+0x1234567);t[i]=mx(c[i]*5+s+g.dg[i]);} memcpy(c,t,8*n);memcpy(o,c,8*n);sort(o,o+n);int k=unique(o,o+n)-o;if(k==cl)return k;cl=k; } }
static u128 cert(const Gr&g,const u64*c0){ certs++; int n=g.n;u64 c[P];memcpy(c,c0,8*n);int k=stable(g,c); if(k==n){u64 a=0,b=0;for(int i=0;i<n;i++)for(int z=0;z<g.dg[i];z++){u64 y=c[i]*3+mx(c[g.nb[i][z]]);a+=mx(y);b+=mx(y^0x5bd1e995deadbeefull);}return (u128)a<<64|b;}
  u64 o[P];memcpy(o,c,8*n);sort(o,o+n);u64 r=0;for(int i=1;i<n;i++)if(o[i]==o[i-1]){r=o[i];break;}u128 best=~(u128)0;for(int i=0;i<n;i++)if(c[i]==r){u64 d[P];memcpy(d,c,8*n);d[i]=mx(c[i]+77);best=min(best,cert(g,d));}return best; }
static u128 certWith(const Gr&g,u64 set){u64 c[P];for(int i=0;i<g.n;i++)c[i]=1+(set>>i&1);return cert(g,c);}
static bool canonical(const Gr&g,const vector<u64>&cand,u64 nw){ if(cand.size()<=1)return true; u64 c[P];for(int i=0;i<g.n;i++)c[i]=1;stable(g,c); auto key=[&](u64 s){u64 k=0;for(;s;s&=s-1)k+=mx(c[__builtin_ctzll(s)]);return k;}; u64 mine=key(nw);vector<u64> tie;for(u64 s:cand)if(s!=nw){u64 k=key(s);if(k>mine)return false;if(k==mine)tie.push_back(s);} if(tie.empty())return true; u128 me=certWith(g,nw);for(u64 s:tie)if(certWith(g,s)<me)return false;return true; }
static bool maybeSymmetric(const Gr&g){u64 c[P];for(int i=0;i<g.n;i++)c[i]=1;return stable(g,c)<g.n;}
// ---------- routes between marks ----------
struct Route{int len;u64 pts;};
struct Finder{ const Gr*g;u64 goals;vector<Route>*to;int cap; void run(int v,u64 used,int len){ if(len>=cap)return; for(int z=0;z<g->dg[v];z++){int x=g->nb[v][z];if(used>>x&1)continue;u64 u2=used|1ull<<x;if(goals>>x&1)to[x].push_back({len+1,u2});run(x,u2,len+1);} } };
static bool fits(int k,int s,u64 mark,const vector<Route>&r){for(auto&x:r)if(forb[x.len+k][__builtin_popcountll(mark&x.pts)+s])return false;return true;}
static void grow(const Gr&g,const Marks&mk,const vector<Chain>&ch);
static void report(const Gr&g,int D,bool br){tab[g.n][D]++;if(br)tabBr[g.n][D]++;}
static bool mine(const Gr&p,const Gr&h){ if(CUT&&p.n<CUT&&h.n>=CUT&&counter++%PARTS!=PART)return false; if(C2&&p.n<C2&&h.n>=C2)return counter2++%P2==Q2;return true; }
static bool counts(const Gr&h){return !(CUT&&h.n<CUT&&PART)&&!(C2&&h.n<C2&&Q2);}
static void addSubsets(Marks&out,u64 base,int from,int k,const bool*ok){for(u64 x=0;x<(1ull<<k);x++)if(ok[__builtin_popcountll(x)])out.push_back(base|x<<from);}
static void grow(const Gr&g,const Marks&mk,const vector<Chain>&ch){ int n=g.n;vector<int> o;for(int i=0;i<n;i++)if(g.dg[i]==2)o.push_back(i);int D=o.size();if(n>=M||n+D>S)return;
  int kmax=min(M-n,(S-n-D)/2+1); bool sym=maybeSymmetric(g); set<pair<u64,u64>> twins; auto twin=[&](const Gr&h,u64 nw){if(!sym)return false;u128 c=certWith(h,nw);return !twins.insert({(u64)(c>>64),(u64)c}).second;};
  int at[P];memset(at,-1,sizeof at);for(size_t i=0;i<ch.size();i++)for(u64 y=ch[i].pts;y;y&=y-1)at[__builtin_ctzll(y)]=i;
  static vector<Route> pool[P][P]; static int level=0; vector<Route>*to=pool[level++]; Space sp;vector<Chain> hc;
  for(int i=0;i+1<D;i++){ int p=o[i]; u64 goals=0;for(int j=i+1;j<D;j++){goals|=1ull<<o[j];to[o[j]].clear();} Finder f{&g,goals,to,7}; f.run(p,1ull<<p,1); u64 live=0; for(int j=i+1;j<D;j++){auto&r=to[o[j]];bool any=false;int need=1;for(size_t z=0;z<ch.size();z++)if(ch[z].rem&&(int)z!=at[p]&&(int)z!=at[o[j]])need=max(need,ch[z].len);for(int k=need;k<=kmax&&!any;k++)for(u64 m:mk){for(int s=0;s<=k&&!any;s++)any=fits(k,s,m,r);if(any)break;}if(any)live|=1ull<<o[j];r.clear();}
    if(!live)continue; f.goals=live;f.cap=P;f.run(p,1ull<<p,1);
    for(int j=i+1;j<D;j++)if(live>>o[j]&1){ int q=o[j];auto&r=to[q];sort(r.begin(),r.end(),[](const Route&a,const Route&b){return a.len<b.len;});
      int need=1;for(size_t z=0;z<ch.size();z++)if(ch[z].rem&&(int)z!=at[p]&&(int)z!=at[q])need=max(need,ch[z].len);     // an untouched removable chain stays removable
      for(int k=need;k<=kmax;k++){ if(D+k-2<1)continue; made++; size_t hit=0;for(;hit<mk.size();hit++){bool any=false;for(int s=0;s<=k&&!any;s++)any=fits(k,s,mk[hit],r);if(any)break;} if(hit==mk.size())continue; cleanKids++;
        Gr h=g;h.n=n+k;for(int z=n;z<n+k;z++)h.dg[z]=0;int a=p;for(int z=0;z<k;z++){h.wire(a,n+z);a=n+z;}h.wire(a,q);u64 nw=((1ull<<k)-1)<<n; sp.build(h);findChains(h,sp,hc); vector<u64> cand;bool good=true;for(auto&x:hc)if(x.rem){if(x.len>k){good=false;break;}if(x.len==k)cand.push_back(x.pts);} if(!good||!canonical(h,cand,nw)||twin(h,nw)||!mine(g,h))continue;
        if(counts(h))report(h,D+k-2,sp.bridge); if(h.n>=M||h.n+D+k-2>S)continue; Marks nm;bool ok[P];for(size_t z=hit;z<mk.size();z++){bool any=false;for(int s=0;s<=k;s++)any|=ok[s]=fits(k,s,mk[z],r);if(any)addSubsets(nm,mk[z],n,k,ok);} vector<Chain> pass=hc; grow(h,nm,pass); } } }
  if(A)for(int j=0;n+j+3<=M;j++)for(int c=3;n+j+c<=M;c++){ int D2=D+j+c-2;if(n+j+c+D2>S)break; bool okc[P];bool some=false;for(int t=0;t<=c;t++)some|=okc[t]=!forb[c][t];if(!some)continue; for(int x:o){ Gr h=g;h.n=n+j+c;for(int z=n;z<h.n;z++)h.dg[z]=0;int a=x;for(int z=0;z<j;z++){h.wire(a,n+z);a=n+z;}h.wire(a,n+j);for(int z=0;z<c;z++)h.wire(n+j+z,n+j+(z+1)%c); sp.build(h);findChains(h,sp,hc);bool e=false;for(auto&y:hc)e|=y.rem;if(e)continue;
      // candidates for L: end cycles with exactly one point of degree 3, together with the marks on their bridge
      vector<u64> cand;for(auto&y:hc)if(y.e0==y.e1&&h.dg[y.e0]==3){u64 s=y.pts|1ull<<y.e0;int pr=y.e0,v=-1;for(int z=0;z<3;z++)if(!(y.pts>>h.nb[pr][z]&1))v=h.nb[pr][z];while(h.dg[v]==2){s|=1ull<<v;int w=h.nb[v][0]==pr?h.nb[v][1]:h.nb[v][0];pr=v;v=w;}cand.push_back(s);} u64 nw=((1ull<<(j+c))-1)<<n; if(!canonical(h,cand,nw)||twin(h,nw)||!mine(g,h))continue; if(counts(h))report(h,D2,true);
      Marks one,nm;addSubsets(one,0,n+j,c,okc);for(u64 m:mk)for(u64 y:one)for(u64 z=0;z<(1ull<<j);z++)nm.push_back(m|y|z<<n); vector<Chain> pass=hc;grow(h,nm,pass); }}
  level--; }
int main(int ac,char**av){ if(ac<4){puts("usage: solo A|B S M [CUT PARTS PART]");return 1;} A=av[1][0]=='A';S=atoi(av[2]);M=atoi(av[3]);if(M>=P)return 1;if(ac>6){CUT=atoi(av[4]);PARTS=atoi(av[5]);PART=atoi(av[6]);}if(ac>9){C2=atoi(av[7]);P2=atoi(av[8]);Q2=atoi(av[9]);if(C2<=CUT)return 1;}
  for(int l=0;l<P;l++)for(int t=0;t<P;t++){forb[l][t]=l==3&&t==0;for(int p:{4,8,16,32,64})if(p>=l+t&&p<=l+2*t)forb[l][t]=true;if(t>l)forb[l][t]=true;}
  for(int n=3;n<=M&&2*n<=S;n++){Gr g;g.n=n;memset(g.dg,0,sizeof g.dg);for(int i=0;i<n;i++)g.wire(i,(i+1)%n);bool ok[P];bool any=false;for(int t=0;t<=n;t++)any|=ok[t]=!forb[n][t];if(!any)continue;if(CUT&&n>=CUT&&counter++%PARTS!=PART)continue;if(C2&&n>=C2&&counter2++%P2!=Q2)continue;if(counts(g))report(g,n,false);Marks m;addSubsets(m,0,0,n,ok);Space s;s.build(g);vector<Chain> c;findChains(g,s,c);grow(g,m,c);}
  for(int n=3;n<=M;n++)for(int D=n;D>0;D--)if(tab[n][D])printf("m=%d D=%d clean=%ld bridged=%ld\n",n,D,tab[n][D],tabBr[n][D]); printf("COMPLETE S=%d M=%d mode %c split %d %d/%d sub %d %d/%d | children %ld clean %ld certificates %ld cpu %.1f\n",S,M,av[1][0],CUT,PART,PARTS,C2,Q2,P2,made,cleanKids,certs,(double)clock()/CLOCKS_PER_SEC); }
