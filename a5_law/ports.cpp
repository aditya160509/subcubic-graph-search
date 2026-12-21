// A5-34, independent connected graph search, 16 Dec 2026.
// g++ -std=c++17 -O3 [-DA5_AUDIT] a5_34_prefix_dot.cpp -o prefix
// prefix N maxdeg ports loc splitDepth numberOfParts index
// N is INCLUSIVE, <=31. loc=1 enforces every nontrivalent vertex
// has only cubic neighbours; loc=0 is for broader positive controls.
#ifdef NDEBUG
#error "assertions must be enabled"
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using W=uint64_t;
using U=unsigned long long;
inline W bit(int i){return W(1)<<i;}
inline int pc(W x){return __builtin_popcountll(x);}
inline int idx(W x){return __builtin_ctzll(x);}  // x != 0
inline W low(W x){return x&-x;}
W a[48]{};                                  // physical adjacency, bits 0..30
int N,Delta,P,loc,splitDepth,nParts,part;
U roots=0,runRoots=0,hits=0,rootHash=0;
U calls[48]{},prefixReject=0,capacityReject=0;
#ifdef A5_AUDIT
constexpr int audit=1;
U tests=0,strictRelabels=0;
int perm[48]{};
// Independent, one endpoint at a time, no pruning by internal degrees.
bool refpath(int v,int t,int l,W seen){
    if(l==0)return v==t;
    if(v==t)return false;
    for(W x=a[v]&~seen;x;x&=x-1)
        if(refpath(idx(x),t,l-1,seen|low(x)))return true;
    return false;
}
void checkFilter(int v,W before,W after,int start,int last,W blocked){
    for(W x=before;x;x&=x-1){
        bool bad=false;
        for(int d:{start,start+4,start+12})if(d<=last)
            bad|=refpath(v,idx(x),d,bit(v)|blocked);
        assert(bool(after&low(x))!=bad);
        ++tests;
    }
}
void verifyPermutation(int n,int end){
    W seen=0;
    for(int i=0;i<n;i++){assert(perm[i]>=0&&perm[i]<n);seen|=bit(perm[i]);}
    assert(seen==bit(n)-1);
    for(int i=0;i<end;i++)for(int j=i+1;j<n;j++){
        bool x=a[i]&bit(j),y=a[perm[i]]&bit(perm[j]);
        if(x!=y){assert(y);++strictRelabels;return;}
    }
    assert(false);
}
#else
constexpr int audit=0;
#endif

// A known strictly larger upper-triangle prefix rules out a lexicographic
// maximum. Every row r < end is already complete in the reference order.
// We only need a witness permutation. A short budget may miss a rejection;
// exhaustion of that budget never rejects anything.
int budget;
W blocks[48][48];
bool larger(int r,int end,int bins,int n){
    W *p=blocks[r],*q=blocks[r+1],cand=p[0],same=~W(0);
    W ref=a[r]&-bit(r+1);
    while(cand){
        if(--budget<=0)return false;
        W t=low(cand);cand^=t;
        W h=a[idx(t)],y=0;
        if(h==same)continue;
        same=h;
        if(r==0&&pc(h)<Delta)continue;
#ifdef A5_AUDIT
        perm[r]=idx(t);
#endif
        int k=0,shift=r+1;
        for(int j=0;j<bins;j++){
            W b=p[j]^(j==0?t:0),b1=b&h,b0=b^b1;
            if(b1){q[k++]=b1;y|=(bit(pc(b1))-1)<<shift;}
            if(b0)q[k++]=b0;
            shift+=pc(b);
        }
        if(y!=ref){
            if(y&low(y^ref)){
#ifdef A5_AUDIT
                int next=r+1;
                for(int b=0;b<k;b++)for(W x=q[b];x;x&=x-1)perm[next++]=idx(x);
                assert(next==n);
                verifyPermutation(n,end);
#endif
                return true;
            }
        }else if(r+1<end&&k>0&&larger(r+1,end,k,n))return true;
    }
    return false;
}
bool noncanonical(int i,int n){
    if(i!=5&&i!=8&&i!=10&&i!=12&&i!=14&&i!=17&&i!=20&&!(i==11&&Delta==5))
        return false;
    budget=200; blocks[0][0]=bit(n)-1;
    return larger(0,i,1,n);
}
// A swap of x<i and i: the bit for the earliest third vertex where
// their neighbourhoods differ must favour x, or the swap increases the code.
bool swapOK(int x,int i){
    W diff=(a[x]^a[i])&~(bit(x)|bit(i));
    return !diff || (a[x]&low(diff));
}

// Remove ends of simple paths of length first, first+4, first+12, up to last.
// seen contains the starting vertex and any vertex excluded from the path.
// Internal vertices necessarily have current degree >=2, unlike endpoints.
template<int first,int last,int next=1>
inline void forbid(int v,W internal,W seen,W& z){
    if constexpr(next==first||next==first+4||next==first+12){
        z&=~(a[v]&~seen);
        if(!z)return;
    }
    if constexpr(next<last){
        for(W h=a[v]&internal;h;h&=h-1){
            forbid<first,last,next+1>(idx(h),internal^low(h),seen|low(h),z);
            if(!z)return;
        }
    }
}
template<int first,int last=first+12>
inline void filter(int v,W inner,W& z,W blocked=0){
    if(!z)return;
    W seen=bit(v)|blocked,mask=inner&~seen;
#ifdef A5_AUDIT
    W before=z;
#endif
    if(last==first+12&&pc(mask)>=first+11)forbid<first,first+12>(v,mask,seen,z);
    else if(pc(mask)>=first+3)forbid<first,first+4>(v,mask,seen,z);
    else forbid<first,first>(v,mask,seen,z);
#ifdef A5_AUDIT
    checkFilter(v,before,z,first,last,blocked);
#endif
}

// A state has vertices 0..n-1 discovered, rows 0..i-1 closed, no edges
// among i..n-1 yet. f marks vertices forced cubic by earlier noncubic rows.
// p ports are still due. inner is the set of vertices of current degree >=2.
void run(int i,int n,int p,W f,W inner);

// Finish one row with k edges still needed, of which any remainder may go
// to new vertices. add is the set of old endpoints provisionally chosen.
// z contains later eligible old endpoints; leader enforces initial segments
// among equal earlier neighbourhoods. memo is local to this state.
void fillrow(int i,int n,int p,W f,W inner,int k,W z,W leader,W add,W* memo){
    if(n+k<=N){
        W fresh=bit(n+k)-bit(n);
        a[i]|=fresh|add;
        for(W h=add;h;h&=h-1)a[idx(h)]|=bit(i);
        bool order=true;
        for(W r=add;r;r&=r-1)if(a[idx(r)]&a[i])order=false;
        for(int x=i-1;x>=0;x--)if(!swapOK(x,i)){order=false;break;}
        if(order){
            for(int x=n;x<n+k;x++)a[x]=bit(i);
            W ff=(loc&&pc(a[i])!=3)?f|a[i]:f;
            run(i+1,n+k,p,ff,inner|bit(i)|add);
            for(int x=n;x<n+k;x++)a[x]=0;
        }
        for(W h=add;h;h&=h-1)a[idx(h)]^=bit(i);
        a[i]^=fresh|add;
    }
    if(!k||n+k>N+pc(z))return;
    for(W eligible=z&leader;eligible;eligible&=eligible-1){
        W y=low(eligible);int j=idx(y);
        W h=z&(-y<<1);
        if(k>1&&h){
            if(!memo[j]){
                W q=(bit(n)-1)&(-y<<1);
                // A cycle with two new edges must use a j-to-w path
                // in the OLD graph minus i. Do not allow i internally.
                filter<2>(j,inner,q,bit(i));
                memo[j]=q|1;  // bit zero is outside h
            }
            h&=memo[j];
        }
        fillrow(i,n,p,f,inner,k-1,h,leader|(y<<1),add|y,memo);
    }
}
// A cheap overestimate of each active degree ceiling near the order cap.
bool impossible(int i,int n,int p,W f,W inner){
    if(n<N-1)return false;
    int left=N-n;
    W available=0,checks=0;
    for(W x=bit(n)-bit(i);x;x&=x-1){
        int v=idx(x),d=pc(a[v]);
        if(d<3){available|=bit(v);if(d+left<3)checks|=bit(v);}
        else if(d<Delta&&!(f&bit(v)))available|=bit(v);
    }
    if(p>pc(available&~f)+left)return true;
    while(checks){
        W x=low(checks);checks^=x;
        int v=idx(x);
        W m=available^x;
        filter<3,7>(v,inner,m);
        int cap=pc(a[v])+left+pc(m);
        if(cap<2)return true;
        if(cap<3&&((x&f)||(--p<0)))return true;
    }
    return false;
}
void run(int i,int n,int p,W f,W inner){
    ++calls[i];
#ifdef A5_AUDIT
    int ports=0;W mask=0,forced=0;
    for(int x=0;x<n;x++){
        assert(a[x]&&a[x]<bit(n)&&!(a[x]&bit(x))&&pc(a[x])<=Delta);
        for(W y=a[x];y;y&=y-1)assert(a[idx(y)]&bit(x));
        if(pc(a[x])>=2)mask|=bit(x);
        if(x<i){
            assert(pc(a[x])>=2);
            ports+=(pc(a[x])==2);
            if(loc&&pc(a[x])!=3)forced|=a[x];
            if(f&bit(x))assert(pc(a[x])==3);
        }else assert(a[x]<bit(i));
    }
    assert(inner==mask&&ports+p==P&&forced==f);
#endif
    if(impossible(i,n,p,f,inner)){++capacityReject;return;}
    if(noncanonical(i,n)){++prefixReject;return;}
    if(i==splitDepth){
        rootHash=rootHash*1000003u+n;
        for(int j=0;j<i;j++)rootHash=rootHash*1000003u+a[j];
        if(int((roots++)%nParts)!=part)return;
        ++runRoots;
    }
    if(n==i){
        if(p==0&&(i>=splitDepth||part==0)){
            ++hits;cout<<"HIT "<<n;
            for(int x=0;x<n;x++)cout<<" "<<a[x];
            cout<<"\n";
        }
        return;
    }
    if(p>N-i-pc(f&-bit(i)))return;
    W Z=0,Z3=0,leader=0;
    for(int j=i+1;j<n;j++){
        int d=pc(a[j]);
        if(d<3)Z3|=bit(j);
        if(d<3||(d<Delta&&!(f&bit(j))))Z|=bit(j);
        if(j==i+1||a[j]!=a[j-1])leader|=bit(j);
    }
    int d=pc(a[i]),lo=(f&bit(i))?3:(p?2:3),hi=(f&bit(i))?3:Delta;
    W memo[48]{};
    if(hi>d){
        // A cycle with one new edge uses an old path of length 3, 7 or 15.
        filter<3>(i,inner,Z);
        Z3&=Z;
    }
    for(int e=max(d,lo);e<=hi;e++){
        W avail=(e==3||!loc)?Z:Z3;
        int k=e-d;
        if(k>N-n+pc(avail))continue;
        fillrow(i,n,p-(e==2),f,inner,k,avail,leader,0,memo);
    }
}
int main(int argc,char**argv){
    if(argc!=8)return 2;
    N=atoi(argv[1]);Delta=atoi(argv[2]);P=atoi(argv[3]);loc=atoi(argv[4]);
    splitDepth=atoi(argv[5]);nParts=atoi(argv[6]);part=atoi(argv[7]);
    assert(3<=Delta&&Delta<N&&N<=45&&P>=0&&P<N&&(loc==0||loc==1));
    assert(1<=splitDepth&&splitDepth<=N&&nParts>=1&&part>=0&&part<nParts);
    cout<<"START "<<N<<" "<<Delta<<" "<<P<<" "<<loc<<" "<<splitDepth<<" "<<nParts<<" "<<part<<" "<<audit<<"\n";
    for(int j=1;j<=Delta;j++){a[0]|=bit(j);a[j]=1;}
    run(1,Delta+1,P,loc&&Delta>3?a[0]:0,1);
    cout<<"CALLS";
    for(int i=1;i<=N;i++)cout<<" "<<calls[i];
    cout<<"\n";
#ifdef A5_AUDIT
    cout<<"AUDIT "<<tests<<" "<<strictRelabels<<"\n";
    assert(strictRelabels==prefixReject);
#endif
    cout<<"COMPLETE "<<roots<<" "<<rootHash<<" "<<runRoots<<" "<<capacityReject<<" "<<prefixReject<<" "<<hits<<endl;
    return cout.good()?0:3;
}
