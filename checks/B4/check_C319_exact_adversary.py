#!/usr/bin/env python3
"""C319: EXACT adversarial reach for the C308 pair game (single transit), all port degrees = d.
A node's 'profile' = vector of reach over its C(d,2) parent pairs. The adversary picks every fork and
every port map, so S_h = set of profiles realisable at height h; keep only Pareto-minimal ones up to
port relabelling (a dominated profile never helps the adversary, reach is monotone in child values).
worst(h) = min over S_h of max entry  (root pair is ours). Exponent = log2(worst)/h.
Forks: random samples of the C304/C308 generator (deduplicated route tables); more samples = stronger adversary.
Usage: check_C319_exact_adversary.py d depth nforks_samples [seed]"""
import importlib.util, itertools, sys, random, math
s=importlib.util.spec_from_file_location("g","checks/B4/check_C308_pair_game.py");g=importlib.util.module_from_spec(s);s.loader.exec_module(g)

def fork_table(E, d):
    zed=[i for i,(a,b) in enumerate(E) if 'Z' in (a,b)]
    xe=list(dict.fromkeys(i for i,(a,b) in enumerate(E) if 'X' in (a,b)))
    ye=list(dict.fromkeys(i for i,(a,b) in enumerate(E) if 'Y' in (a,b)))
    if len(zed)!=d or len(xe)!=d or len(ye)!=d: return None  # skip loops/multi-pole edges
    zi={e:k for k,e in enumerate(zed)}; xi={e:k for k,e in enumerate(xe)}; yi={e:k for k,e in enumerate(ye)}
    T={}
    for pair,poles in g.routes(E):
        P=frozenset(zi[e] for e in pair); opt=[]
        ok=True
        for pole,mp in (('X',xi),('Y',yi)):
            if pole in poles:
                a,b=poles[pole]
                if a is None or b is None or a==b: ok=False; break
                opt.append(frozenset((mp[a],mp[b])))
            else: opt.append(None)
        if ok: T.setdefault(P,set()).add(tuple(opt))
    return tuple(sorted((tuple(sorted(P)),tuple(sorted(tuple(tuple(sorted(o)) if o else () for o in r) for r in v))) for P,v in T.items()))

def main(d, depth, ns, seed=1):
    rng=random.Random(seed)
    pairs=list(itertools.combinations(range(d),2)); pidx={p:k for k,p in enumerate(pairs)}
    perms=list(itertools.permutations(range(d)))
    pperm=[[pidx[tuple(sorted((pi[a],pi[b])))] for a,b in pairs] for pi in perms]
    forks=set()
    for _ in range(ns):
        t=fork_table(g.rand_fork(rng,d,d,d),d)
        if t: forks.add(t)
    # compile: for each fork, list per parent pair of options (xpairidx or -1, ypairidx or -1)
    F=[]
    for t in forks:
        comp=[[] for _ in pairs]
        for P,opts in t:
            for xo,yo in opts:
                comp[pidx[P]].append((pidx[xo] if xo else -1, pidx[yo] if yo else -1))
        F.append(comp)
    print(f"d={d}: {len(F)} distinct fork route-tables from {ns} samples",flush=True)
    def views(p): return {tuple(p[q[k]] for k in range(len(pairs))) for q in pperm}
    def reduce(S):
        allv=sorted({v for p in S for v in views(p)})
        keep=[]
        for v in sorted(allv,key=sum):
            if any(all(a<=b for a,b in zip(k,v)) for k in keep): continue
            keep.append(v)
        # canonical reps
        reps={}
        for v in keep: reps.setdefault(min(views(v)),v)
        return list(reps.values())
    S=[tuple([1]*len(pairs))]
    for h in range(1,depth+1):
        V=[v for p in S for v in views(p)]
        new=set()
        for comp in F:
            for vx in V:
                for vy in V:
                    new.add(tuple(max([(vx[a] if a>=0 else 0)+(vy[b] if b>=0 else 0) for a,b in comp[k]],default=0) for k in range(len(pairs))))
        S=reduce(new)
        w=min(max(p) for p in S)
        print(f"h={h}: |S|={len(S)} worst root reach {w}/{2**h} exp {math.log2(max(w,1))/h:.3f}",flush=True)

if __name__=="__main__":
    a=[int(x) for x in sys.argv[1:]]; main(*a)
