// g++ -std=c++17 -O3 checks/mid/scale16.cpp -o /tmp/mid
#include <bits/stdc++.h>
using namespace std;
using U=uint32_t;
using Count=uint64_t;
int c;
constexpr U forbidden=(1u<<2)|(1u<<4)|(1u<<8)|(1u<<16);
int high(U x){ assert(x); return 31-__builtin_clz(x); }
int low(U x){ assert(x); return __builtin_ctz(x); }
int sizeOf(U x){return __builtin_popcount(x);}
double sec(){return double(clock())/CLOCKS_PER_SEC;}
struct Turn {
    int x,y; U lens;
    bool operator<(const Turn& t)const{return tie(x,y,lens)<tie(t.x,t.y,t.lens);}
};
using Key=vector<Turn>;
map<Key,int> parts;
int fmax16;
int residue=0,split=1;
Count chunks;
// Rotate a signature back to every possible origin.
void record(const Key& key,int cost){
    U feet=0;
    for(auto e:key)feet|=1u<<e.x|1u<<e.y;
    for(;feet;feet&=feet-1){
        int off=c-low(feet);
        Key k;
        for(auto [x,y,m]:key){
            x=(x+off)%c; y=(y+off)%c;
            k.push_back({min(x,y),max(x,y),m});
        }
        sort(k.begin(),k.end());
        auto it=parts.emplace(k,cost);
        if(!it.second)it.first->second=min(it.first->second,cost);
    }
}
namespace local {
constexpr int N=1024;
int adj[N][3],deg[N];
bool vis[N];
Count calls,done;
void add(int x,int y){
    assert(x<N && y<N && deg[x]<3 && deg[y]<3);
    adj[x][deg[x]++]=y; adj[y][deg[y]++]=x;
}
// All new cycles are a new ear plus an old path.
struct Rule {int n,i,j,h;};
vector<Rule> rules;
// An already shorter return stays shorter under every further extension.
bool canonical(int n){
    int dist[N],q[N];
    for(auto a:rules){
        if(a.h<=1)continue;
        fill(dist+a.n,dist+n,-1);
        int head=0,tail=1;
        q[0]=a.n;dist[a.n]=1;
        while(head<tail){
            int x=q[head++],d=dist[x]+1;
            if(d>=a.h)continue;
            for(int t=0;t<deg[x];t++){
                int y=adj[x][t];
                if(y<a.n){
                    if(y!=a.i && (a.i || y==a.j))return false;
                }else if(dist[y]<0){dist[y]=d;q[tail++]=y;}
            }
        }
    }
    return true;
}
void paths(int x,int l,U *lens){
    lens[x]|=1u<<min(l,31);
    vis[x]=true;
    for(int a=0;a<deg[x];a++){
        int y=adj[x][a];
        if(!vis[y])paths(y,l+1,lens);
    }
    vis[x]=false;
}
uint64_t bits[64];
U live[64],allowed[64];int leftCount;
void bitpaths(int x,int l,U *lens,uint64_t used){
    if(live[x]){
        lens[x]|=1u<<min(l,31);
        live[x]&=allowed[l];
        if(!live[x] && !--leftCount)return;
    }
    uint64_t v=bits[x]&~used;
    while(v && leftCount){
        int y=__builtin_ctzll(v);
        bitpaths(y,l+1,lens,used|(1ULL<<y));
        v&=v-1;
    }
}
void turns(int x,int l,U *lens){
    if(x<c){assert(l<=c/2);lens[x]|=1u<<l;return;}
    vis[x]=true;
    for(int a=0;a<deg[x];a++){
        int y=adj[x][a];
        if(!vis[y])turns(y,l+1,lens);
    }
    vis[x]=false;
}
void capture(int d,int rankMinusTriangles){
    ++done;
    Key k;
    for(int i=0;i<c;i++)if(deg[i]==3){
        U lens[32]={};
        vis[i]=true; turns(adj[i][2],1,lens); vis[i]=false;
        for(int j=i+1;j<c;j++)if(lens[j])k.push_back({i,j,lens[j]});
    }
    assert(!k.empty());
    int cost=2+7*d-2*rankMinusTriangles;
    record(k,cost);
}
void ears(int i,int n,int f,int r,int second,int frozen){
    ++calls;
    while(i<n && deg[i]==3)i++;
    if(i==n){
        if(rules.size()>=4 || chunks++%split==Count(residue))capture(frozen,r);
        return;
    }
    if(i)ears(i+1,n,f,r,second,frozen+1);
    U lens[N];
    fill(lens,lens+n,0);
    int targets[N],count=0;
    for(int j=i?second+1:1;j<n;j++){
        if(deg[j]!=2 || (j>=c && j<=i))continue;
        int nf=f+(i==0)+(j<c);
        if(nf>fmax16)continue;
        // The first clockwise gap is a smallest gap among all feet.
        if(j<c){
            if(!i && 2*j>c)continue;
            if(i){
                if(j+second>c)continue;
                bool close=false;
                for(int x=j-second+1;x<min(c,j+second);x++)
                    if(deg[x]==3)close=true;
                if(close)continue;
            }
        }
        targets[count++]=j;
    }
    if(!count)return;
    if(n>64)paths(i,0,lens);
    else{
        for(int a=0;a<n;a++){
            bits[a]=(1ULL<<adj[a][0])|(1ULL<<adj[a][1]);
            if(deg[a]==3)bits[a]|=1ULL<<adj[a][2];
            live[a]=0;
        }
        leftCount=count;
        for(int a=0;a<count;a++)live[targets[a]]=~0u;
        bitpaths(i,0,lens,1ULL<<i);
        if(!leftCount)return;
    }
    for(int a=0;a<count;a++){
        int j=targets[a];
        int nf=f+(i==0)+(j<c);
        assert(lens[j]);
        U old=lens[j];
        int hmax=c-high(old);
        for(int h=1;h<=hmax;h++){
            U sums=old<<h;
            if(sums&forbidden)continue;
            int x=i;
            for(int t=0;t<h-1;t++){add(x,n+t);x=n+t;}
            add(x,j);
            rules.push_back({n,i,j,h});
            if(canonical(n+h-1) && (rules.size()!=4 || chunks++%split==Count(residue))) ears(i?i+1:c,n+h-1,nf,r+1-(nf-f)+(i==0)-int((sums>>3)&1),i?second:j,frozen);
            rules.pop_back();
            deg[i]--;deg[j]--;
            fill(deg+n,deg+n+h-1,0);
        }
    }
}
void generate(){
    double start=sec();
    for(int l=0;l<64;l++)for(int h=1;h+l<=c;h++)
        if(!(forbidden>>(l+h)&1))allowed[l]|=1u<<h;
    fmax16=(c+6)/4;
    if(c==31 || c==30 || c==15 || c==14)fmax16--;
    for(int i=0;i<c;i++)add(i,(i+1)%c);
    ears(0,c,0,0,0,0);
    int mincost=INT_MAX;map<int,int> hist;
    for(auto& [key,cost]:parts){
        mincost=min(mincost,cost);U feet=0;
        for(auto t:key)feet|=(1u<<t.x)|(1u<<t.y);
        hist[sizeOf(feet)]++;
    }
    cout<<"c="<<c<<" local="<<calls<<" completions="<<done<<" keys="<<parts.size()
        <<" chunks="<<chunks<<" mincost="<<mincost<<" cpu="<<sec()-start;
    for(auto [f,k]:hist)cout<<" f"<<f<<"="<<k;
    cout<<endl;
}
}

namespace assembly {
struct Set {
    U feet;
    int cost,priority;
    bool root;
    Key edges;
};
// Among all orientations that put a foot at zero, keep a least first set.
Key normalize(const Key &key,U feet){
    Key best=key;
    for(U w=feet;w;w&=w-1)for(int s:{-1,1}){
        Key trial;
        for(auto [x,y,m]:key){
            int a=(c+s*(x-low(w)))%c,b=(c+s*(y-low(w)))%c;
            trial.push_back({min(a,b),max(a,b),m});
        }
        sort(trial.begin(),trial.end());
        best=min(best,trial);
    }
    return best;
}
vector<Set> sets[32];
int cheapest[32],bill[32];
struct Edge {int to;U owner,lens;};
vector<Edge> graph[32];
Count steps,leaves,roots,pairs;
int shard=0,mod=1,relax=0;
void prepare(){
    fill(cheapest,cheapest+32,100000);
    cheapest[1]=9;
    for(int i=0;i<c;i++){
        graph[i]={{(i+1)%c,0,2},{(i+c-1)%c,0,2}};
        sets[i].push_back({1u<<i,9,0,true,{}});
    }
    for(auto& [key,cost]:parts){
        U feet=0;int nt=0;
        for(auto [x,y,m]:key){
            feet|=(1u<<x)|(1u<<y); nt+=sizeOf(m);
        }
        int f=sizeOf(feet);
        cheapest[f]=min(cheapest[f],cost);
        bool root=!(normalize(key,feet)<key);
        for(int i=0;i+high(feet)<c;i++){
            Key E;
            for(auto [x,y,m]:key)E.push_back({x+i,y+i,m});
            sets[i].push_back({feet<<i,cost,f*100000+cost*1000+nt,root,move(E)});
        }
    }
    for(int i=1;i<=c;i++){
        bill[i]=100000;
        for(int j=1;j<=i;j++)bill[i]=min(bill[i],bill[i-j]+cheapest[j]);
    }
    for(int i=0;i<c;i++)sort(sets[i].begin(),sets[i].end(),[](const Set&a,const Set&b){
        return tie(a.priority,a.edges)<tie(b.priority,b.edges);
    });
}
// One turn per old set. Saturate paths at 31, since even one
// more edge would then exceed the longest circle.
void walk(int x,U used,U owners,U lengths,U *out){
    out[x]|=lengths;
    for(auto [y,b,m]:graph[x])if(!(used>>y&1)&&!(owners&b)){
        U d=0;
        do{
            uint64_t v=uint64_t(lengths)<<low(m);
            d|=U(v)|((v>>32)?1u<<31:0);
            m&=m-1;
        }while(m);
        walk(y,used|(1u<<y),owners|b,d,out);
    }
}
struct Paths {
    U blocked,ready=0,row[32][32];
    U get(int x,int y){
        if(ready>>y&1)swap(x,y);
        if(!(ready>>x&1)){
            fill(row[x],row[x]+c,0);
            walk(x,1u<<x,blocked,1,row[x]);ready|=1u<<x;
        }
        return row[x][y];
    }
    bool accepts(const Set &s){
        for(auto [x,y,m]:s.edges){
            U p=get(x,y);
            if(high(p)+high(m)>c)return false;
            for(;m;m&=m-1)if((p<<low(m))&forbidden)return false;
        }
        return true;
    }
};
bool useCut=true;
Count pruned,forced;
struct Cover {
    Paths& path;
    U parent;
    int limit;
    using Entry=const Set*;
    Cover *prev;
    vector<Entry> moves[32];
    U built=0;
    unordered_map<U,pair<int,int>> memo;
    Cover(Paths& p,U free,int bound,Cover *prev):path(p),parent(free),limit(bound),prev(prev){}
    const vector<Entry>& options(int x){
        if(!(built>>x&1)){
            built|=1u<<x;
            if(prev){
                for(auto s:prev->options(x))
                    if((s->feet&parent)==s->feet&&path.accepts(*s))moves[x].push_back(s);
            }else for(auto& s:sets[x]){
                if(s.priority>limit)break;
                if((s.feet&parent)==s.feet&&path.accepts(s))moves[x].push_back(&s);
            }
        }
        return moves[x];
    }
    // Two independent minima: total cost and number of forced
    // singleton sites. Later turns can only reduce the option list.
    pair<int,int> solve(U free){
        if(!free)return {0,0};
        if(auto it=memo.find(free);it!=memo.end())return it->second;
        int x=low(free);
        int cost=INT_MAX/2,marks=32;
        for(auto s:options(x))if((s->feet&free)==s->feet){
            U feet=s->feet; int price=s->cost;
            auto [a,b]=solve(free^feet);
            cost=min(cost,a+price);
            marks=min(marks,b+(sizeOf(feet)==1));
            if(!marks&&cost==bill[sizeOf(free)])break;
        }
        return memo[free]={cost,marks};
    }
};
Count mix(Count z){
    z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
    z=(z^(z>>27))*0x94d049bb133111ebULL;
    return z^(z>>31);
}
vector<const Set*> stackSets;
void rec(U free,int left,int limit,int t,Count first,Cover *prev){
    ++steps;
    if(!free){
        if(!leaves++) {
            cout<<"FIRST slack="<<left;
            for(auto s:stackSets){
                cout<<" ["<<s->feet<<":"<<s->cost;
                for(auto [x,y,m]:s->edges)cout<<" "<<x<<","<<y<<","<<m;
                cout<<"]";
            }
            cout<<endl;
        }
        return;
    }
    Paths path; path.blocked=~((1u<<t)-1);
    Cover cover(path,free,limit,prev);
    int i=low(free);
    Count id=0;
    const vector<Cover::Entry> *list=prev?&prev->options(i):nullptr;
    size_t cnt=list?list->size():sets[i].size();
    for(size_t j=0;j<cnt;j++){
        const auto &s=list?*(*list)[j]:sets[i][j];
        ++id;
        if(s.priority>limit)break;
        if((t==0&&!s.root)||(s.feet&free)!=s.feet)continue;
        U next=free^s.feet;
        if(left-s.cost<bill[sizeOf(next)])continue;
        if(t==1&&mix(first*0x9e3779b97f4a7c15ULL+id)%mod!=Count(shard))continue;
        if(t && !path.accepts(s))continue;
        if(useCut&&t>=2&&sizeOf(next)<=14){
            auto [cost,marks]=cover.solve(next);
            if(marks)++forced;
            if(cost>left-s.cost){++pruned;continue;}
        }
        if(!t)++roots;
        if(t==1)++pairs;
        for(auto [x,y,m]:s.edges){
            graph[x].push_back({y,1u<<t,m});graph[y].push_back({x,1u<<t,m});
        }
        stackSets.push_back(&s);
        rec(next,left-s.cost,t?limit:s.priority,t+1,id,t&&useCut?&cover:nullptr);
        stackSets.pop_back();
        for(auto [x,y,m]:s.edges){graph[x].pop_back();graph[y].pop_back();}
    }
}
void run(){
    double start=sec();
    prepare();
    rec((1u<<c)-1,2*c+15+relax,INT_MAX,0,0,nullptr);
    assert(steps&&roots);
    cout<<"shard="<<shard<<"/"<<mod<<" roots="<<roots<<" pairs="<<pairs
        <<" states="<<steps<<" cut="<<pruned<<" forced="<<forced<<" leaves="<<leaves<<" cpu="<<sec()-start<<endl;
}
}
// Keep the entire per-residue file until the final assembly succeeds.
void save(const string& file){
    ofstream out(file);
    out.exceptions(ios::badbit|ios::failbit);
    out<<"MID4D4 "<<c<<" "<<residue<<" "<<split<<" "<<chunks<<" "<<parts.size()<<'\n';
    for(const auto& [k,cost]:parts){
        out<<cost<<" "<<k.size();
        for(auto [x,y,m]:k)out<<" "<<x<<" "<<y<<" "<<m;
        out<<'\n';
    }
    out<<"END\n";
    out.close();
}
void loadParts(const string& prefix,int total){
    Count common=0;
    for(int id=0;id<total;id++){
        string tag;int C,a,b;Count chunks,n;
        ifstream in(prefix+to_string(id));
        in.exceptions(ios::badbit|ios::failbit);
        in>>tag>>C>>a>>b>>chunks>>n;
        if(!id)common=chunks;
        assert(tag=="MID4D4"&&C==c&&a==id&&b==total&&common==chunks);
        for(Count i=0;i<n;i++){
            int cost,k;
            in>>cost>>k;
            assert(k>0&&k<=28);
            Key key(k);
            for(auto& [x,y,m]:key){
                in>>x>>y>>m;assert(x>=0&&x<y&&y<c&&m&&high(m)<=c/2);
            }
            auto it=parts.emplace(key,cost);
            if(!it.second)it.first->second=min(it.first->second,cost);
        }
        in>>tag;assert(tag=="END");
    }
    assert(common&&parts.size());
    cout<<"c="<<c<<" files="<<total<<" keys="<<parts.size()<<endl;
}
#ifdef NDEBUG
#error Keep assertions enabled
#endif
int main(int argc,char**argv){
    using namespace assembly;
    if(argc<2)return 2;
    c=stoi(argv[1]);
    assert(c>=9&&c<=31&&c!=16);
    if(argc>2&&string(argv[2])=="gen"){
        assert(argc==6);
        residue=stoi(argv[3]);split=stoi(argv[4]);
        assert(0<=residue&&residue<split);
        local::generate();save(string(argv[5])+to_string(residue));
        return 0;
    }
    assert(argc<=6||argc==8);
    if(argc>2)shard=stoi(argv[2]);
    if(argc>3)mod=stoi(argv[3]);
    if(argc>4)relax=stoi(argv[4]);
    if(argc>5)useCut=stoi(argv[5])!=0;
    assert(0<=shard&&shard<mod);
    if(argc==8)loadParts(argv[6],stoi(argv[7]));
    else local::generate();
    run();
    return leaves&&!relax?1:0;
}
