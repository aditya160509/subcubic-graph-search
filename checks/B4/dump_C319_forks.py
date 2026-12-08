#!/usr/bin/env python3
"""Dump compiled fork route tables for check_C319_exact.cpp. Usage: d nsamples seed > file
Format: nforks npairs; per fork, per pair: nopts then (xpair ypair) with -1 = child not visited."""
import importlib.util, itertools, sys, random
s=importlib.util.spec_from_file_location("c","checks/B4/check_C319_exact_adversary.py");c=importlib.util.module_from_spec(s);s.loader.exec_module(c)
d,ns,seed=map(int,sys.argv[1:4]); rng=random.Random(seed)
NOPEND=len(sys.argv)>4 and sys.argv[4]=="nopend"
def pendant(E):
    """True if some nonempty set S of singletons has exactly one edge to vertices outside S other than Z (re-hangable region)."""
    sing=sorted({v for e in E for v in e if isinstance(v,int)})
    for r in range(1,len(sing)+1):
        for S in itertools.combinations(sing,r):
            S=set(S); out=sum(1 for a,b in E if (a in S)!=(b in S) and 'Z' not in (a,b))
            if out<=1: return True
    return False
pairs=list(itertools.combinations(range(d),2)); pidx={p:k for k,p in enumerate(pairs)}
forks=set()
for _ in range(ns):
    E=c.g.rand_fork(rng,d,d,d)
    if NOPEND and pendant(E): continue
    t=c.fork_table(E,d)
    if t: forks.add(t)
print(len(forks),len(pairs))
for t in sorted(forks):
    comp=[[] for _ in pairs]
    for P,opts in t:
        for xo,yo in opts: comp[pidx[P]].append((pidx[xo] if xo else -1, pidx[yo] if yo else -1))
    for o in comp: print(len(o),*[x for ab in o for x in ab])
