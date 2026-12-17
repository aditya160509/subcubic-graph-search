#!/usr/bin/env python3
"""A2-P V5: exact LOCAL bounded-bay census. Full genbg runs are operator work."""
import argparse
from collections import Counter
from dataclasses import dataclass
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import random
import re
import shutil
import subprocess
import sys

@dataclass(frozen=True)
class Profile:
    a: int
    b: int
    ha: tuple
    hb: tuple
    pa: int
    pb: int

    @property
    def n(self):
        return self.a + self.b

    @property
    def e(self):
        v=3*self.n-6+sum(d-3 for d in self.ha+self.hb)
        assert v%2==0
        return v//2

def profiles():
    # Exactly the a2-155 no-adjacent-hub / C4-wedge manifest intersected
    # with 16 <= |F| <= 22. The original arithmetic replay is pinned in the receipt.
    records = (
        [Profile(s,s,(),(4,4),2,4) for s in range(8,12)]
        + [Profile(8,9,(),(4,5),0,6)]
        + [Profile(s,s,(4,),(4,),3,3) for s in range(8,12)]
        + [Profile(8,9,(4,),(5,),1,5)]
    )
    result={f"P{i:02}":p for i,p in enumerate(sorted(records,key=lambda q:(q.n,q.a,q.ha,q.hb)),1)}
    assert len(result)==10
    return result

def bits(v):
    while v:
        b=v&-v
        yield b.bit_length()-1
        v^=b

def mask(vs):
    return sum(1<<v for v in set(vs))

def graph(n, E):
    G=[0]*n
    for u,v in E:
        if u==v or G[u]&(1<<v):
            raise ValueError("not simple")
        G[u]|=1<<v
        G[v]|=1<<u
    return G

def g6parse(row):
    if row.startswith(">>graph6<<"):
        row=row[10:]
    if not row or not 0 <= ord(row[0])-63 < 63:
        raise ValueError("not single-byte-order graph6")
    n=ord(row[0])-63
    counts=n*(n-1)//2
    if len(row)!=1+(counts+5)//6 or any(not 63<=ord(v)<=126 for v in row):
        raise ValueError("graph6 length or alphabet")
    words=[ord(c)-63 for c in row[1:]]
    E=[]
    j=0
    for v in range(n):
        for u in range(v):
            if words[j//6] & (1 << (5-j%6)):E.append((u,v))
            j+=1
    if counts%6 and (words[-1] & ((1<<(6-counts%6))-1)):
        raise ValueError("nonzero graph6 padding")
    return graph(n,E)

def g6(G):
    n=len(G)
    assert n<63
    bs=[int(bool(G[u]&(1<<v))) for v in range(n) for u in range(v)]
    bs.extend([0]*(-len(bs)%6))
    return chr(63+n)+''.join(chr(63+sum(bs[i+j]<<(5-j) for j in range(6))) for i in range(0,len(bs),6))

def comp(G,S):
    while S:
        frontier=S&-S
        todo=frontier
        while frontier:
            nbr=0
            for u in bits(frontier):nbr|=G[u]
            frontier=nbr&S&~todo
            todo|=frontier
        yield todo
        S^=todo

def local_shore_failure(G, markmask):
    """Check all connected >=4 shores via boundary deletion of at most 5 sites."""
    n=len(G);allv=(1<<n)-1
    for k in range(6):
        for S in combinations(range(n),k):
            for U in comp(G,allv^mask(S)):
                if U.bit_count()<4:continue
                if (U&markmask).bit_count() > 5:continue
                K=0
                for v in bits(U):K|=G[v]
                K&=~U
                if (U&markmask).bit_count()+K.bit_count()<=5:
                    return tuple(bits(U)),tuple(bits(K))
    return None

def exact_cycle(G,nlen,roots=None):
    """Two internally disjoint half-paths; their union is a literal simple cycle."""
    n=len(G)
    if nlen > n:return None
    d=nlen//2
    starts=range(n) if roots is None else roots
    for s in starts:
        tab=[[] for _ in G]
        allowed=((1<<n)-1)^((1<<(s+1))-1) if roots is None else ((1<<n)-1)^(1<<s)
        def emit(u,used,path):
            if len(path)==d+1:
                interior=used^((1<<s)|(1<<u))
                for oth,trail in tab[u]:
                    if not interior&oth:
                        return path+trail[-2:0:-1]
                tab[u].append((interior,path))
                return None
            for v in bits(G[u] & allowed & ~used):
                w=emit(v, used|(1<<v),path+(v,))
                if w:return w
            return None
        cyc=emit(s,1<<s,(s,))
        if cyc:
            assert len(cyc)==len(set(cyc))==nlen
            assert all(G[x]&(1<<y) for x,y in zip(cyc,cyc[1:]+cyc[:1]))
            return cyc
    return None

def dyadic(G,roots=None):
    n=4
    while n<=len(G):
        w=exact_cycle(G,n,roots)
        if w:return w
        n*=2
    return None

def body_filter(G,p):
    A=(1<<p.a)-1
    B=((1<<p.n)-1)^A
    if len(G)!=p.n or any(G[v]& (A if v<p.a else B) for v in range(p.n)):
        raise ValueError("wrong graph6 order or genbg colour numbering")
    D=[m.bit_count() for m in G]
    pa=sum(d==2 for d in D[:p.a]);pb=sum(d==2 for d in D[p.a:])
    ha=tuple(sorted(d for d in D[:p.a] if d>3));hb=tuple(sorted(d for d in D[p.a:] if d>3))
    if min(D)<2 or (ha,hb,pa,pb)!=(p.ha,p.hb,p.pa,p.pb):return "profile",None
    if any(D[v]>=4 and any(D[z]>=4 for z in bits(G[v])) for v in range(len(G))):
        return "adjacent-hubs",None
    allv=(1<<len(G))-1
    if any(len(list(comp(G,allv^cut)))!=1 for cut in [0]+[1<<i for i in range(len(G))]):
        return "not-2connected",None
    w=dyadic(G)
    if w:return "body-dyadic",w
    U=local_shore_failure(G,mask(v for v in range(len(G)) if D[v]==2))
    if U:return "a2-147-cut",U
    return "body-pass",None

def mixed_choices(marks,A):
    pairs=[(u,v) for u,v in combinations(marks,2) if bool(A&(1<<u)) != bool(A&(1<<v))]
    for P,Q in combinations(pairs,2):
        if set(P)&set(Q):continue
        yield P,Q,tuple(v for v in marks if v not in P+Q)

def overlay(G,P,Q,pure,retain):
    # A retained pure double IS an existing vertex of F, outside X.
    # An omitted pure singleton is a new actual gate adjacent to a marked F tip.
    # K excludes those singleton gates until its exterior return is supplied.
    n=len(G);remove=mask(v for v,k in zip(pure,retain) if k)
    X=((1<<n)-1)^remove
    if X.bit_count()<=15 or len(list(comp(G,X)))!=1:
        return None
    if any((G[v]&X).bit_count()!=2 for v in bits(remove)):
        return None
    E=[(u,v) for u in range(n) for v in bits(G[u]) if u<v]
    K=graph(n+2,E+[(u,n) for u in P]+[(v,n+1) for v in Q])
    idx=n+2
    gates=[]
    X_edges=E+[(u,n) for u in P]+[(v,n+1) for v in Q]
    for v,k in zip(pure,retain):
        if k:gates.append(v)
        else:
            gates.append(idx)
            X_edges.append((v,idx))
            idx+=1
    local=graph(idx,X_edges)
    assert len(set(gates+[n,n+1]))==4
    boundary=0
    for v in bits(X):boundary|=local[v]
    assert boundary&~X==mask(gates+[n,n+1])
    assert all(local[g].bit_count()==(2 if k else 1) for g,k in zip(gates,retain))
    assert all(G[g]==0 or not(G[g]&remove) for g in bits(remove))
    return K,X,gates

def scan_profile(stream,p,profile_id,out):
    stream_sha=sha256(); audit_sha=sha256()
    counts=Counter()
    examples={}
    byorder=Counter()
    survivors=out/'survivors.jsonl'
    with survivors.open('w',encoding='utf-8') as sl:
        def record(tag,record):
            counts[tag]+=1
            audit_sha.update((json.dumps([tag,record],separators=(',',':'))+'\n').encode())
            examples.setdefault(tag,record)
        for line in stream:
            row=line.strip()
            if not row or row==">>graph6<<":continue
            if row.startswith(">>graph6<<"):row=row[10:]
            stream_sha.update((row+'\n').encode())
            counts["read"]+=1
            G=g6parse(row)
            state,data=body_filter(G,p)
            record(state,[row,data])
            if state!="body-pass":continue
            marks=[v for v in range(len(G)) if G[v].bit_count()==2]
            for P,Q,pure in mixed_choices(marks,(1<<p.a)-1):
                for retain in product([False,True],repeat=2):
                    variant=[P,Q,pure,retain]
                    o=overlay(G,P,Q,pure,retain)
                    if o is None:
                        record("overlay-interface-reject",[row,variant])
                        continue
                    K,X,gates=o
                    w=dyadic(K,roots=[len(G),len(G)+1])
                    if w:
                        record("overlay-dyadic",[row,variant,w])
                        continue
                    r=dict(profile=profile_id,F=row,K=g6(K),X=list(bits(X)),mixed=[P,Q],
                           pure_marks=pure,pure_doubles=retain,real_pure_gates=gates)
                    record("overlay-survivor",r)
                    sl.write(json.dumps(r,sort_keys=True)+'\n')
                    byorder[X.bit_count()]+=1
    return dict(counts=dict(sorted(counts.items())), examples=examples, X_orders=dict(byorder),
                input_sha256=stream_sha.hexdigest(), audit_sha256=audit_sha.hexdigest(),
                survivors_sha256=file_sha(survivors))

def gen_command(exe,p,r,m):
    return [exe,'-c','-g','-Z1','-d2:2',f'-D{max((3,)+p.ha)}:{max((3,)+p.hb)}',
            str(p.a),str(p.b),f'{p.e}:{p.e}',f'{r}/{m}']

def file_sha(p):
    d=sha256()
    with open(p,'rb') as f:
        for line in iter(lambda:f.read(1<<20),b''):d.update(line)
    return d.hexdigest()

def scan(args):
    p=profiles()[args.profile]
    a=Path(args.out)
    a.mkdir(parents=True,exist_ok=False)
    summary=dict(profile=args.profile,n=p.n,source_sha256=file_sha(__file__))
    if args.filter:
        summary.update(mode='external-stream',certifying=False)
        summary.update(scan_profile(sys.stdin,p,args.profile,a))
    else:
        try:r,m=map(int,args.shard.split('/'))
        except ValueError:raise ValueError('shard must be r/M') from None
        if not 0<=r<m:raise ValueError('require 0 <= r < M')
        exe=shutil.which(args.genbg) if args.genbg else (shutil.which('genbg') or shutil.which('nauty-genbg'))
        if exe is None:raise RuntimeError('Install nauty genbg, or pass --genbg /path/to/genbg')
        command=gen_command(exe,p,r,m)
        summary.update(mode='genbg',shard=[r,m],command=command,generator_sha256=file_sha(exe))
        with (a/'genbg.stderr').open('w',encoding='utf-8') as err:
            with subprocess.Popen(command,stdout=subprocess.PIPE,stderr=err,encoding='ascii') as f:
                try:summary.update(scan_profile(f.stdout,p,args.profile,a))
                except BaseException:
                    f.terminate()
                    raise
                if f.wait()!=0:raise RuntimeError('genbg failed; partial run is not a receipt')
        txt=(a/'genbg.stderr').read_text(encoding='utf-8')
        cnt=re.findall(r'^>Z\s+([0-9]+)\s+graphs? generated\b',txt,re.M)
        if len(cnt)!=1 or int(cnt[0])!=summary['counts'].get('read',0):
            raise RuntimeError('expected exact genbg footer count; not a complete run')
        summary.update(genbg_footer_count=int(cnt[0]),certifying=True)
    (a/'receipt.json').write_text(json.dumps(summary,sort_keys=True,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(summary,sort_keys=True))

def merge(paths):
    seen={}; allcounts=Counter()
    for fname in paths:
        p=Path(fname)
        q=json.loads(p.read_text(encoding='utf-8'))
        tag=q['profile'];r,m=q['shard']
        if not q['certifying'] or tag not in profiles() or q['n']!=profiles()[tag].n or not 0<=r<m:
            raise ValueError('noncertifying or invalid receipt')
        if file_sha(p.parent/'survivors.jsonl')!=q['survivors_sha256']:
            raise ValueError('changed survivor file')
        if q['genbg_footer_count']!=q['counts'].get('read',0):
            raise ValueError('genbg footer count mismatch')
        cmd=q['command']
        if cmd!=gen_command(cmd[0],profiles()[tag],r,m):
            raise ValueError('genbg flags mismatch')
        key=(tag,r)
        if key in seen:raise ValueError('duplicate receipt')
        seen[key]=q
        allcounts.update(q['counts'])
    for tag in profiles():
        rows=[q for (g,_),q in seen.items() if g==tag]
        if not rows or len({q['shard'][1] for q in rows})!=1 or {q['shard'][0] for q in rows}!=set(range(rows[0]['shard'][1])):
            raise ValueError(f'missing or inconsistent shards for {tag}')
    for k in ['source_sha256','generator_sha256']:
        if len({q[k] for q in seen.values()})!=1:raise ValueError('mixed executable or source revisions')
    if any(q['source_sha256']!=file_sha(__file__) for q in seen.values()):
        raise ValueError('merging script must match shard script')
    print(json.dumps(dict(coverage='all ten profiles',certifying=True,shards=len(seen),counts=dict(allcounts)),
                     sort_keys=True))

def self_test():
    P=profiles()
    assert Counter(p.n for p in P.values())=={16:2,17:2,18:2,20:2,22:2}
    assert len(list(mixed_choices(list(range(6)),0b11)))==12  # not all marks balance 3+3
    # Independent DFS reference on small graphs, plus explicit 16-length graph.
    rng=random.Random(64158)
    def old(G,k):
        def rec(s,z,M,d):
            if d==k:return bool(G[z]&(1<<s))
            return any(rec(s,v,M|(1<<v),d+1) for v in bits(G[z]&~M) if v>s)
        return any(rec(s,s,1<<s,1) for s in range(len(G)))
    for n in range(4,11):
        for _ in range(25):
            G=graph(n,[uv for uv in combinations(range(n),2) if rng.random()<0.32])
            assert g6parse(g6(G))==G
            for k in (4,8):
                assert old(G,k)==bool(exact_cycle(G,k))
    def cycle(n):
        return graph(n,[(i,(i+1)%n) for i in range(n)])
    c=cycle(16)
    assert len(dyadic(c))==16 and len(dyadic(c,roots=[4]))==16
    c=cycle(6)
    assert dyadic(c) is None
    # Literal a2-156 six-defect ring: these two restored turns are dyadic-free.
    G=graph(8,[(v,(v+1)%6) for v in range(6)]+[(0,6),(1,6),(2,7),(5,7)])
    assert dyadic(G) is None and dyadic(G,roots=[6,7]) is None
    # Exact same physical 16-site interface: six selected marks in a C16 solely
    # for overlay tests; c already fails the cycle test and is NOT a survivor.
    c=cycle(16)
    R=overlay(c,(0,1),(2,5),(3,4),(False,False))
    K,X,gates=R
    assert len(K)==18 and X.bit_count()==16 and gates==[18,19]
    assert overlay(c,(0,1),(2,5),(3,4),(True,False)) is None # |X|=15
    # A retained double is an EXISTING exterior vertex, not a duplicate.
    c18=graph(18,[(v,(v+1)%18) for v in range(18)]+[(2,5)])
    O=overlay(c18,(0,1),(4,7),(3,6),(True,True))
    assert O and O[1].bit_count()==16 and O[2]==[3,6] and len(O[0])==20
    # Compare the boundary-deletion method against direct set enumeration.
    for n in range(4,10):
        for _ in range(10):
            G=graph(n,[e for e in combinations(range(n),2) if rng.random()<0.40])
            M=mask(v for v in range(n) if rng.random()<0.5)
            def und(S):
                K=0
                for v in bits(S):K|=G[v]
                return (K&~S).bit_count()
            literal=any(S.bit_count()>=4 and len(list(comp(G,S)))==1
                        and (S&M).bit_count()+und(S)<=5 for S in range(1,1<<n))
            assert literal==bool(local_shore_failure(G,M))
    # A power can be created by the restored caps even when F has none.
    k=graph(8,[(v,(v+1)%6) for v in range(6)]+[(0,6),(3,6),(1,7),(4,7)])
    assert len(dyadic(k))==8 and len(dyadic(k,roots=[6,7]))==8
    print('manifest PASS: 10 oriented profiles; F-orders 16,17,18,20,22')
    print('cycle/graph6 PASS: 175 graph6 round trips, 350 independent DFS checks, literal C16')
    print('literal gate ownership, dyadic-producing mixed caps, unbalanced marks, and 60 cut tests PASS')
    print('no full census or external generator run performed')

def entry():
    a=argparse.ArgumentParser(description=__doc__)
    modes=a.add_mutually_exclusive_group(required=True)
    modes.add_argument('--self-test',action='store_true')
    modes.add_argument('--manifest',action='store_true')
    modes.add_argument('--run',metavar='PROFILE',choices=profiles())
    modes.add_argument('--filter',metavar='PROFILE',choices=profiles())
    modes.add_argument('--merge',nargs='+',metavar='receipt.json')
    a.add_argument('--out')
    a.add_argument('--shard',default='0/1')
    a.add_argument('--genbg')
    q=a.parse_args()
    if q.self_test:self_test();return
    if q.merge:merge(q.merge);return
    if q.manifest:
        for tag,p in profiles().items():
            print(json.dumps(dict(profile=tag,n=p.n,a=p.a,b=p.b,ha=p.ha,hb=p.hb,pa=p.pa,pb=p.pb,
                                  command=gen_command(q.genbg or 'genbg',p,0,1)),sort_keys=True))
        return
    if not q.out:a.error('scan modes need --out to a new output directory')
    q.profile=q.run or q.filter
    scan(q)

if __name__=='__main__':entry()
