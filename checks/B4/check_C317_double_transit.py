#!/usr/bin/env python3
"""C317: the C308/C309 reach game with physical double transits.
A parent route may enter a child pole twice (two disjoint transits). The child then needs two
vertex-disjoint routes in its own quotient (each grandchild used by at most one of them).
reach1[pair] = best leaves with one transit; reach2[{pair1,pair2}] = best with two disjoint transits.
Compare: single-transit reach (C308) vs reach with doubles, on random trees and on C309's adversarial
hill-climb (same mutation moves, score = max root reach with doubles)."""
import importlib.util, random, itertools, sys, collections, math, copy
s=importlib.util.spec_from_file_location("g","checks/B4/check_C308_pair_game.py");g=importlib.util.module_from_spec(s);s.loader.exec_module(g)

def routes2(E, maxvisit=2):
    """simple-in-singletons Z..Z routes; poles X,Y may be visited up to maxvisit times.
    returns list of (frozenset{e1,e2}, poles: dict pole->list of (in,out)), plus vertex sets used."""
    adj=collections.defaultdict(list)
    for i,(a,b) in enumerate(E): adj[a].append((b,i)); adj[b].append((a,i))
    zed=[i for i,(a,b) in enumerate(E) if 'Z' in (a,b)]
    out=[]
    for e1 in zed:
        u=E[e1][0] if E[e1][1]=='Z' else E[e1][1]
        def dfs(v, cnt, used, inedge, poles, verts):
            for w,i in adj[v]:
                if i==inedge or i in used: continue
                p2={k:list(x) for k,x in poles.items()}
                if v in ('X','Y'): p2[v][-1]=(p2[v][-1][0],i)
                if w=='Z':
                    if i!=e1: out.append((frozenset((e1,i)),p2,frozenset(verts)))
                    continue
                if w in ('X','Y'):
                    if cnt.get(w,0)>=maxvisit: continue
                elif w in verts: continue
                c2=dict(cnt);
                if w in ('X','Y'): c2[w]=c2.get(w,0)+1; p2.setdefault(w,[]).append((i,None))
                dfs(w,c2,used|{i},i,p2,verts|{w})
        poles={}; cnt={}
        if u in ('X','Y'): poles[u]=[(e1,None)]; cnt[u]=1
        dfs(u,cnt,{e1},e1,poles,{u})
    return out

def solve(v, doubles=True):
    """returns (R1, R2): R1[pair]=reach, R2[frozenset{pair1,pair2}]=reach of two vertex-disjoint routes."""
    if v['leaf']:
        ps=[frozenset(p) for p in itertools.combinations(range(v['deg']),2)]
        R1={p:1 for p in ps}
        R2={frozenset((p,q)):1 for p,q in itertools.combinations(ps,2) if not (p&q)}  # leaf: both transits through one leaf count once
        return R1,R2
    X1,X2=solve(v['X'],doubles); Y1,Y2=solve(v['Y'],doubles)
    mx=1 if not doubles else 2
    rs=[]
    for pair,poles,verts in routes2(v['E'],mx):
        P=frozenset(v['zidx'][e] for e in pair); r=0; ok=True
        for pole,S1,S2,mp in (('X',X1,X2,v['xmap']),('Y',Y1,Y2,v['ymap'])):
            tr=poles.get(pole,[])
            cps=[]
            for a,b in tr:
                if b is None or a==b: ok=False; break
                cps.append(frozenset((mp[a],mp[b])))
            if not ok: break
            if len(cps)==1: r+=S1.get(cps[0],0)
            elif len(cps)==2:
                if cps[0]&cps[1]: ok=False; break
                r+=S2.get(frozenset(cps),0)
        if ok: rs.append((P,r,verts,poles))
    R1={}
    for P,r,_,_ in rs: R1[P]=max(R1.get(P,0),r)
    R2={}
    if doubles:
        # two vertex-disjoint routes at this fork; each pole used by at most one of them, single transit
        singles=[(P,r,vs) for P,r,vs,po in rs if all(len(x)==1 for x in po.values())]
        for (P,r,vs),(Q,q,ws) in itertools.combinations(singles,2):
            if P&Q or (vs&ws): continue
            k=frozenset((P,Q)); R2[k]=max(R2.get(k,0),r+q)
    return R1,R2

def score(T,doubles): return max(solve(T,doubles)[0].values(),default=0)

def mutate(T,rng):
    T2=copy.deepcopy(T); ns=[]
    def walk(v):
        if not v['leaf']: ns.append(v); walk(v['X']); walk(v['Y'])
    walk(T2); v=rng.choice(ns)
    if rng.random()<0.6:
        k=rng.choice(['xmap','ymap']); keys=list(v[k]); vals=list(v[k].values()); rng.shuffle(vals); v[k]=dict(zip(keys,vals))
    else:
        E=g.rand_fork(rng,v['deg'],v['X']['deg'],v['Y']['deg']); v['E']=E
        xe=list(dict.fromkeys(i for i,(a,b) in enumerate(E) if 'X' in (a,b))); ye=list(dict.fromkeys(i for i,(a,b) in enumerate(E) if 'Y' in (a,b)))
        rng.shuffle(xe); rng.shuffle(ye)
        v['xmap']={e:k for k,e in enumerate(xe)}; v['ymap']={e:k for k,e in enumerate(ye)}
        v['zidx']={e:k for k,e in enumerate(i for i,(a,b) in enumerate(E) if 'Z' in (a,b))}
    return T2

if __name__=="__main__":
    mode,depth,t,n=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4])
    if mode=="random":
        rng=random.Random(7)
        for k in range(n):
            T=g.build(rng,depth,t); a=score(T,False); b=score(T,True)
            assert b>=a, "doubles can only add routes"
            print(f"tree {k}: single {a}/{2**depth} exp {math.log2(max(a,1))/depth:.3f} | double {b} exp {math.log2(max(b,1))/depth:.3f}",flush=True)
    else:  # adversarial: minimise reach WITH doubles
        base=int(sys.argv[6]) if len(sys.argv)>6 else 2000
        for r in range(n):
            rng=random.Random(base+r); T=g.build(rng,depth,t); best=score(T,True)
            for it in range(int(sys.argv[5])):
                T2=mutate(T,rng); sc=score(T2,True)
                if sc<=best: T,best=T2,sc
                if it%250==0: print(f"  seed {base+r} iter {it}: double-reach {best}/{2**depth}",flush=True)
            sg=score(T,False)
            print(f"adv restart {r}: double-reach {best}/{2**depth} exp {math.log2(max(best,1))/depth:.3f} (single on same tree {sg}, exp {math.log2(max(sg,1))/depth:.3f})",flush=True)
