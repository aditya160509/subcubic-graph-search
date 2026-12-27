// cost(part) = 2 + 7 d - 2 (rank - triangles), d = points of degree 2 in the part. A bad graph has total cost <= 2c + 15.
// PARTS: built from W by paths. First path 0 -> j (j <= c/2). Then the oldest open inner point is closed (degree 2) or gets a path to a later open inner point or to a free point of W.
// No normal form for the paths, no smallest gap: every part is found, mostly many times. ASSEMBLY: exact cover of W, site by site; the set at 0 has the most feet.
// Split run: second16 c gen file GK GS [seconds]  writes the parts found below every GK-th fourth path; second16 c [extra] [seconds] [K S] file1 file2 ... reads all of them.
// Cycle test: W plus at most one passage per part (necessary condition only). usage: second16 c [extra budget] [seconds] [shards shard]
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <ctime>
#include <vector>
#include <map>
#include <set>
#include <algorithm>
#include <string>
using namespace std;typedef uint32_t U;static int c;static U PW;static double tl=1e9;static bool stop;
static const int MX=400;static int g[MX][3],dg[MX],n;static bool us[MX];static long nodes,fin,K=1,Sh=0,cnt;static int big;
typedef vector<pair<pair<int,int>,U>> Sig;static map<Sig,int> best;
static U L[MX];static void walk(int x,int l){if(l<=31)L[x]|=1u<<l;us[x]=1;if(l<31)for(int k=0;k<dg[x];k++)if(!us[g[x][k]])walk(g[x][k],l+1);us[x]=0;}
static void turn(int x,int l,U*o){for(int k=0;k<dg[x];k++){int y=g[x][k];if(us[y])continue;if(y<c){o[y]|=1u<<(l+1);continue;}us[y]=1;turn(y,l+1,o);us[y]=0;}}
static void record(int d,int R){fin++;big=max(big,n);Sig s;for(int i=0;i<c;i++)if(dg[i]==3){U o[32]={};us[i]=1;int y=g[i][2];if(y<c)o[y]|=2;else{us[y]=1;turn(y,1,o);us[y]=0;}us[i]=0;for(int j=i+1;j<c;j++)if(o[j])s.push_back({{i,j},o[j]});}
 int cost=2+7*d-2*R;auto it=best.find(s);if(it==best.end())best[s]=cost;else it->second=min(it->second,cost);}
static bool okl(U p,int h){int top=31-__builtin_clz(p);return h+top<=c&&!((p<<h)&PW);}
static long GK=1,GS=0,gc=0;static int ne=1;
static void go(int i,int d,int R){if(stop)return;if((++nodes&4095)==0&&clock()>tl*CLOCKS_PER_SEC){stop=1;return;}while(i<n&&dg[i]==3)i++;if(i==n){if(ne>=4||gc++%GK==GS)record(d,R);return;}
 go(i+1,d+1,R);U M[MX];for(int x=0;x<n;x++)L[x]=0;walk(i,0);memcpy(M,L,sizeof(U)*n);int n0=n;
 for(int t=0;t<n0;t++){if(dg[t]!=2||(t>=c&&t<=i))continue;for(int h=1;h<c;h++){if(!okl(M[t],h))continue;if(h==1&&(M[t]&2))continue;
   int a=i;for(int k=1;k<h;k++){g[a][dg[a]++]=n;g[n][0]=a;dg[n]=1;a=n++;}g[a][dg[a]++]=t;g[t][dg[t]++]=a;int tri=((M[t]<<h)>>3)&1;
   ne++;if(ne!=4||gc++%GK==GS)go(i+1,d,R+(t>=c)-tri);ne--;n=n0;dg[i]--;dg[t]--;}}}
struct Set{U f;int cost,nf;Sig s;};static vector<Set> at[32];static int cheap[33];static long st,leaves,cuts;static vector<pair<int,U>> E[32];static vector<int> own[32];static int minleft;
static void rp(int x,U used,U ow,U len,U*o){o[x]|=len;for(size_t k=0;k<E[x].size();k++){int y=E[x][k].first,w=own[x][k];if(used>>y&1||(w>=0&&(ow>>w&1)))continue;U m=E[x][k].second,r=0;for(U z=m;z;z&=z-1){int b=__builtin_ctz(z);uint64_t v=(uint64_t)len<<b;r|=(U)v;if(v>>32)r|=1u<<31;}rp(y,used|1u<<y,w>=0?ow|1u<<w:ow,r,o);}}
static bool fits(const Set&s){int last=-1;U o[32];for(auto&e:s.s){int x=e.first.first,y=e.first.second;if(x!=last){memset(o,0,sizeof o);rp(x,1u<<x,0,1,o);last=x;}for(U z=e.second;z;z&=z-1){int h=__builtin_ctz(z);if(!okl(o[y],h))return 0;}}return 1;}
// lists of still possible sets, filtered again after each of the first levels; share[i] = least cost per foot of a possible set through i (times 27720): a lower bound for the rest
typedef vector<const Set*> Lst;static const int DEEP=4;
static void cover(U fr,int left,int k,int mf,const vector<Lst>&A,const vector<long>&share){if(stop)return;st++;if((st&255)==0&&clock()>tl*CLOCKS_PER_SEC){stop=1;return;}if(!fr){leaves++;minleft=max(minleft,left);return;}int i=__builtin_ctz(fr);
 bool fresh=k<=DEEP;   // lists at these levels are already tested against everything placed
 for(auto q:A[i]){const Set&s=*q;if((s.f&~fr)||(k&&s.nf>mf))continue;U r=fr&~s.f;int l=left-s.cost;if(l<cheap[__builtin_popcount(r)])continue;long b=0;for(U z=r;z;z&=z-1)b+=share[__builtin_ctz(z)];if(b>27720L*l)continue;if(k==1&&cnt++%K!=Sh)continue;if(s.nf>1&&!fresh&&!fits(s)){cuts++;continue;}
  for(auto&e:s.s){int x=e.first.first,y=e.first.second;E[x].push_back({y,e.second});own[x].push_back(k);E[y].push_back({x,e.second});own[y].push_back(k);}
  if(k+1<=DEEP&&r){int m2=k?mf:s.nf;vector<Lst> B(c);vector<long> sh(c,1L<<40);bool dead=0;for(U z=r;z;z&=z-1){int x=__builtin_ctz(z);for(auto t:A[x]){if((t->f&~r)||t->nf>m2||t->cost>l)continue;if(t->nf>1&&s.nf>1&&!fits(*t)){cuts++;continue;}B[x].push_back(t);long w=27720L*t->cost/t->nf;for(U y=t->f;y;y&=y-1){int v=__builtin_ctz(y);sh[v]=min(sh[v],w);}}}
    long b2=0;for(U z=r;z;z&=z-1)b2+=sh[__builtin_ctz(z)];if(b2<=27720L*l)cover(r,l,k+1,m2,B,sh);}
  else cover(r,l,k+1,k?mf:s.nf,A,share);
  for(auto&e:s.s){int x=e.first.first,y=e.first.second;E[x].pop_back();own[x].pop_back();E[y].pop_back();own[y].pop_back();}}}
int main(int ac,char**av){c=atoi(av[1]);bool gen=ac>2&&!strcmp(av[2],"gen");int extra=0;if(gen){GK=atol(av[4]);GS=atol(av[5]);if(ac>6)tl=atof(av[6]);}else{extra=ac>2?atoi(av[2]):0;if(ac>3)tl=atof(av[3]);if(ac>5)K=atol(av[4]),Sh=atol(av[5]);}PW=(1u<<4)|(1u<<8)|(1u<<16);
 n=c;for(int i=0;i<c;i++){g[i][0]=(i+1)%c;g[i][1]=(i+c-1)%c;dg[i]=2;}for(int x=0;x<n;x++)L[x]=0;walk(0,0);U M[32];memcpy(M,L,sizeof(U)*c);
 if(!gen&&ac>6){long GKs=0;for(int q=6;q<ac;q++){FILE*f=fopen(av[q],"r");long C,a,b,m,tot;if(!f||fscanf(f,"%ld %ld %ld %ld %ld",&C,&a,&b,&tot,&m)!=5||C!=c||b!=q-6||a!=ac-6||(GKs&&GKs!=tot)){puts("BAD FILE");return 2;}GKs=tot;for(long i=0;i<m;i++){int co,k;if(fscanf(f,"%d %d",&co,&k)!=2)return 2;Sig z;for(int j=0;j<k;j++){int x,y;U l;if(fscanf(f,"%d %d %u",&x,&y,&l)!=3)return 2;z.push_back({{x,y},l});}auto it=best.find(z);if(it==best.end())best[z]=co;else it->second=min(it->second,co);}char e[8];if(fscanf(f,"%7s",e)!=1||strcmp(e,"END")){puts("BAD END");return 2;}fclose(f);}}
 else for(int j=1;2*j<=c;j++)for(int h=1;h<c;h++){if(!okl(M[j],h)||(h==1&&j==1))continue;int a=0;for(int k=1;k<h;k++){g[a][dg[a]++]=n;g[n][0]=a;dg[n]=1;a=n++;}g[a][dg[a]++]=j;g[j][dg[j]++]=a;int tri=((M[j]<<h)>>3)&1;go(c,0,-tri);n=c;dg[0]=dg[j]=2;}
 double t1=double(clock())/CLOCKS_PER_SEC;if(stop){printf("c=%d parts: TIME nodes %ld\n",c,nodes);return 1;}
 if(gen){FILE*f=fopen(av[3],"w");fprintf(f,"%d %ld %ld %ld %zu\n",c,GK,GS,gc,best.size());for(auto&z:best){fprintf(f,"%d %zu",z.second,z.first.size());for(auto&e:z.first)fprintf(f," %d %d %u",e.first.first,e.first.second,e.second);fputc('\n',f);}fputs("END\n",f);if(fclose(f))return 3;printf("gen c=%d %ld/%ld chunks %ld nodes %ld parts %zu largest n %d cpu %.1f\n",c,GS,GK,gc,nodes,best.size(),big,t1);return 0;}
 map<Sig,int> all;for(auto&z:best)for(int r=0;r<c;r++)for(int m=0;m<2;m++){Sig s;for(auto&e:z.first){int x=e.first.first,y=e.first.second;if(m)x=(c-x)%c,y=(c-y)%c;x=(x+r)%c;y=(y+r)%c;s.push_back({{min(x,y),max(x,y)},e.second});}sort(s.begin(),s.end());auto it=all.find(s);if(it==all.end())all[s]=z.second;else it->second=min(it->second,z.second);}
 for(int i=0;i<c;i++){E[i]={{(i+1)%c,2u},{(i+c-1)%c,2u}};own[i]={-1,-1};at[i].push_back({1u<<i,9,1,{}});}for(int i=1;i<=c;i++)cheap[i]=9*i;map<int,int> lo;int zero=0;
 for(auto&z:all){U f=0;for(auto&e:z.first)f|=1u<<e.first.first|1u<<e.first.second;int k=__builtin_popcount(f);zero+=f&1;at[__builtin_ctz(f)].push_back({f,z.second,k,z.first});if(!lo.count(k)||lo[k]>z.second)lo[k]=z.second;}
 for(int i=1;i<=c;i++)for(auto&z:lo)if(z.first<=i)cheap[i]=min(cheap[i],cheap[i-z.first]+z.second);
 minleft=-1;vector<Lst> A0(c);vector<long> s0(c,0);for(int i=0;i<c;i++)for(auto&z:at[i])A0[i].push_back(&z);cover((c==32?0:(1u<<c))-1,2*c+15+extra,0,0,A0,s0);
 printf("c=%d extra=%d shard %ld/%ld %s part nodes %ld finished %ld (%.1fs) largest n %d keys with foot 0: %d | cover states %ld cuts %ld leaves %ld%s cpu %.1f\n",c,extra,Sh,K,stop?"TIME":"COMPLETE",nodes,fin,t1,big,zero,st,cuts,leaves,leaves?(" best slack "+to_string(minleft)).c_str():"",double(clock())/CLOCKS_PER_SEC);return stop;}
