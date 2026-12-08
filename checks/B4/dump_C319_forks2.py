#!/usr/bin/env python3
"""Dump fork tables WITH double transits (C317 semantics) for check_C319_exact2.cpp.
Profile index space: 0..np-1 single pairs; np..np+nq-1 unordered pairs of disjoint pairs ("doubles").
R1 options per parent pair: (xuse, yuse); use = -1 none, pair idx, or double idx (two transits through that child).
R2 options per parent double {P,Q}: two vertex-disjoint fork routes, each pole used by <=1 route, single transit (C317).
Usage: d nsamples seed"""
import importlib.util, itertools, sys, random, collections
s=importlib.util.spec_from_file_location("g","checks/B4/check_C308_pair_game.py");g=importlib.util.module_from_spec(s);s.loader.exec_module(g)
s2=importlib.util.spec_from_file_location("t","checks/B4/check_C317_double_transit.py");t=importlib.util.module_from_spec(s2);s2.loader.exec_module(t)
d,ns,seed=map(int,sys.argv[1:4]); rng=random.Random(seed)
NOPEND=len(sys.argv)>4 and sys.argv[4]=="nopend"
def pendant(E):
    """True if some nonempty set S of singletons has <=1 edge to vertices outside S other than Z (re-hangable region, C319 §8)."""
    sing=sorted({v for e in E for v in e if isinstance(v,int)})
    for r in range(1,len(sing)+1):
        for S in itertools.combinations(sing,r):
            S=set(S)
            if sum(1 for a,b in E if (a in S)!=(b in S) and 'Z' not in (a,b))<=1: return True
    return False
pairs=list(itertools.combinations(range(d),2)); pid={p:k for k,p in enumerate(pairs)}; np_=len(pairs)
dbl=[(i,j) for i,j in itertools.combinations(range(np_),2) if not set(pairs[i])&set(pairs[j])]; did={frozenset(x):np_+k for k,x in enumerate(dbl)}
def use(cps):
    if not cps: return -1
    if len(cps)==1: return pid[tuple(sorted(cps[0]))]
    a,b=(pid[tuple(sorted(c))] for c in cps); return did.get(frozenset((a,b)),None)
seen=set(); out=[]
for _ in range(ns):
    E=g.rand_fork(rng,d,d,d)
    if NOPEND and pendant(E): continue
    zed=[i for i,(a,b) in enumerate(E) if 'Z' in (a,b)]
    xe=list(dict.fromkeys(i for i,(a,b) in enumerate(E) if 'X' in (a,b))); ye=list(dict.fromkeys(i for i,(a,b) in enumerate(E) if 'Y' in (a,b)))
    if len(zed)!=d or len(xe)!=d or len(ye)!=d: continue
    zi={e:k for k,e in enumerate(zed)}; xi={e:k for k,e in enumerate(xe)}; yi={e:k for k,e in enumerate(ye)}
    T1=collections.defaultdict(set); singles=[]
    for pair,poles,verts in t.routes2(E,2):
        P=tuple(sorted(zi[e] for e in pair)); ok=True; us=[]
        for pole,mp in (('X',xi),('Y',yi)):
            cps=[]
            for a,b in poles.get(pole,[]):
                if b is None or a==b: ok=False; break
                cps.append((mp[a],mp[b]))
            if not ok: break
            if len(cps)==2 and set(cps[0])&set(cps[1]): ok=False; break
            u=use(cps)
            if u is None: ok=False; break
            us.append(u)
        if not ok: continue
        T1[pid[P]].add(tuple(us))
        if all(len(x)==1 for x in poles.values()): singles.append((pid[P],tuple(us),verts))
    T2=collections.defaultdict(set)
    for (P,u,vs),(Q,w,ws) in itertools.combinations(singles,2):
        if set(pairs[P])&set(pairs[Q]) or (vs&ws): continue
        xu=u[0] if u[0]>=0 else w[0]; yu=u[1] if u[1]>=0 else w[1]
        T2[did[frozenset((P,Q))]].add((xu,yu))
    key=tuple(tuple(sorted(T1[k])) for k in range(np_))+tuple(tuple(sorted(T2[np_+k])) for k in range(len(dbl)))
    if key in seen: continue
    seen.add(key); out.append(key)
print(len(out),np_,len(dbl))
for key in out:
    for o in key: print(len(o),*[x for ab in o for x in ab])
