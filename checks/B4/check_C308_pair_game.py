#!/usr/bin/env python3
"""C308: the t-port pair game on random binary fork trees.
Each fork = random clean quotient (poles X,Y,Z, cubic singletons) satisfying the C304 cut
rules and normalisation (U connected, each singleton <=1 Z-edge). Child pole X's edges are
identified (random bijection) with the Z-edges of X's own fork quotient.
good(v) = set of parent pairs {e,f} (Z-edges of v) admitting a simple route visiting X and Y
once each whose induced child pairs are good in the children. Leaves: every pair good.
Also: reach(v,pair) = max number of leaves visitable (route may visit one child only).
"""
import importlib.util, random, itertools, sys, collections
s=importlib.util.spec_from_file_location("m","checks/B4/check_C304_tport_quotient.py");m=importlib.util.module_from_spec(s);s.loader.exec_module(m)

def conn(E):
    adj=collections.defaultdict(set)
    for a,b in E:
        if 'Z' in (a,b): continue
        adj[a].add(b); adj[b].add(a)
    seen={'X'};st=['X']
    while st:
        v=st.pop()
        for w in adj[v]:
            if w not in seen: seen.add(w); st.append(w)
    return 'Y' in seen

def rand_fork(rng, dZ, dX, dY):
    while True:
        ns=rng.randint(0,6)
        E=m.gen(dX,dY,dZ,ns,rng)
        if E is None: continue
        zc=collections.Counter(x for a,b in E for x in (a,b) if 'Z' in (a,b) and x!='Z')
        if any(isinstance(v,int) and c>1 for v,c in zc.items()): continue
        if not conn(E): continue
        V=['X','Y','Z']+list(range(ns))
        if not m.cuts_ok(V,E): continue
        return E

def routes(E):
    """all simple Z..Z routes (as (e_in_Z, e_out_Z, visited poles with their in/out edge idx))"""
    adj=collections.defaultdict(list)
    for i,(a,b) in enumerate(E): adj[a].append((b,i)); adj[b].append((a,i))
    zed=[i for i,(a,b) in enumerate(E) if 'Z' in (a,b)]
    out=[]
    for e1 in zed:
        u=E[e1][0] if E[e1][1]=='Z' else E[e1][1]
        def dfs(v, seen, inedge, poles):
            # poles: dict pole->(in_edge, out_edge)
            for w,i in adj[v]:
                if i==inedge: continue
                if w=='Z':
                    if i>e1 or True:
                        out.append((e1,i,dict(poles), v, inedge))
                    continue
                if w in seen: continue
                p2=dict(poles)
                if v in ('X','Y'): p2[v]=(p2[v][0], i)
                if w in ('X','Y'): p2[w]=(i,None)
                seen.add(w); dfs(w,seen,i,p2); seen.discard(w)
        poles={}
        if u in ('X','Y'): poles[u]=(e1,None)
        dfs(u,{u},e1,poles)
    res=[]
    for e1,e2,poles,last,inedge in out:
        if e1==e2: continue
        if last in ('X','Y'): poles[last]=(poles[last][0], e2)
        res.append((frozenset((e1,e2)), poles))
    return res

def build(rng, depth, t):
    dZ=rng.randint(4,t)
    return node(rng, depth, dZ, t)

def node(rng, depth, dZ, t):
    if depth==0: return {'leaf':True,'deg':dZ}
    dX=rng.randint(4,t); dY=rng.randint(4,t)
    E=rand_fork(rng,dZ,dX,dY)
    X=node(rng,depth-1,dX,t); Y=node(rng,depth-1,dY,t)
    # map pole edge idx -> child's Z-edge local index 0..deg-1
    xe=[i for i,(a,b) in enumerate(E) if 'X' in (a,b) for _ in range(sum(1 for z in (a,b) if z=='X'))]
    ye=[i for i,(a,b) in enumerate(E) if 'Y' in (a,b) for _ in range(sum(1 for z in (a,b) if z=='Y'))]
    xe=list(dict.fromkeys(xe)); ye=list(dict.fromkeys(ye))
    rng.shuffle(xe); rng.shuffle(ye)
    zed=[i for i,(a,b) in enumerate(E) if 'Z' in (a,b)]
    return {'leaf':False,'E':E,'X':X,'Y':Y,'xmap':{e:k for k,e in enumerate(xe)},'ymap':{e:k for k,e in enumerate(ye)},
            'zidx':{e:k for k,e in enumerate(zed)},'deg':dZ}

def solve(v):
    """returns dict pair(frozenset of local Z indices) -> (good:bool, reach:int)"""
    if v['leaf']:
        return {frozenset(p):(True,1) for p in itertools.combinations(range(v['deg']),2)}
    SX=solve(v['X']); SY=solve(v['Y'])
    best={}
    for pair,poles in routes(v['E']):
        P=frozenset(v['zidx'][e] for e in pair)
        g=True; r=0; both=('X' in poles and 'Y' in poles)
        for pole,S,mp in (('X',SX,v['xmap']),('Y',SY,v['ymap'])):
            if pole in poles:
                a,b=poles[pole]
                if a is None or b is None or a==b: g=False; continue
                cp=frozenset((mp[a],mp[b]))
                gg,rr=S.get(cp,(False,0)); g=g and gg; r+=rr
        g=g and both
        og,orr=best.get(P,(False,0))
        best[P]=(og or g, max(orr,r))
    return best

def main(trials=30, depth=5, t=6, seed=3):
    rng=random.Random(seed)
    for d in range(1,depth+1):
        frac=[];reachexp=[]
        for _ in range(trials):
            T=build(rng,d,t); S=solve(T)
            n=len(S) or 1
            frac.append(sum(1 for g,_ in S.values() if g)/max(1,len(S)))
            mr=max((r for _,r in S.values()),default=0)
            reachexp.append(mr)
        print(f"depth {d}: mean frac root pairs fully winnable {sum(frac)/len(frac):.3f}, min {min(frac):.3f} | max reach min/mean {min(reachexp)}/{sum(reachexp)/len(reachexp):.1f} of {2**d} leaves")
        sys.stdout.flush()

if __name__=="__main__":
    a=sys.argv[1:]; main(*(int(x) for x in a))
