#!/usr/bin/env python3
"""C304 test: in a t-port fork quotient (poles X,Y = children, Z = exterior, other
vertices cubic singletons), does EVERY pair of Z-edges admit a simple path, starting
and ending with those Z-edges, that visits both X and Y?

Cut conditions (from a simple cyclically 4-edge-connected cubic ambient graph):
  - every nonempty proper vertex set of the quotient has cut >= 3;
  - a set S with >= 2 original vertices on both sides has cut >= 4
    (poles count as >= 2 original vertices).
Random multigraph generation (configuration model) with rejection; small orders.
"""
import random, itertools, sys
from collections import defaultdict

def gen(dX, dY, dZ, ns, rng):
    stubs = ['X']*dX + ['Y']*dY + ['Z']*dZ
    for i in range(ns): stubs += [i]*3
    if len(stubs) % 2: return None
    rng.shuffle(stubs)
    E = [(stubs[2*i], stubs[2*i+1]) for i in range(len(stubs)//2)]
    for a, b in E:
        if a == b: return None
    # singletons: no parallel edges between two singletons (simple ambient)
    cnt = defaultdict(int)
    for a, b in E:
        if isinstance(a, int) and isinstance(b, int):
            k = (min(a, b), max(a, b)); cnt[k] += 1
            if cnt[k] > 1: return None
    return E

def weight(v): return 1 if isinstance(v, int) else 2

def cuts_ok(V, E):
    V = list(V); n = len(V)
    for r in range(1, n):
        for S in itertools.combinations(V, r):
            if V[0] not in S: continue  # each cut once
            S = set(S)
            c = sum(1 for a, b in E if (a in S) != (b in S))
            ws = sum(weight(v) for v in S); wt = sum(weight(v) for v in V if v not in S)
            if c < 3: return False
            if ws >= 2 and wt >= 2 and c < 4: return False
    return True

def both_child_path(E, e1, e2):
    # simple path from Z via edge e1 ... to Z via edge e2, visiting X and Y; Z not interior
    adj = defaultdict(list)
    for i, (a, b) in enumerate(E):
        adj[a].append((b, i)); adj[b].append((a, i))
    start = E[e1][0] if E[e1][1] == 'Z' else E[e1][1]
    end = E[e2][0] if E[e2][1] == 'Z' else E[e2][1]
    if start == end:
        return start in ('X', 'Y') and False  # would need visiting a pole twice
    target_edge = e2
    sys.setrecursionlimit(10000)
    def dfs(v, seen):
        if v == end:
            return 'X' in seen and 'Y' in seen
        for w, i in adj[v]:
            if w == 'Z' or w in seen: continue
            seen.add(w)
            if dfs(w, seen): return True
            seen.discard(w)
        return False
    return dfs(start, {start})

def main(trials=200000, seed=1):
    rng = random.Random(seed)
    stats = defaultdict(lambda: [0, 0])  # (dX,dY,dZ) -> [graphs, graphs_with_bad_pair]
    examples = []
    for _ in range(trials):
        dX, dY = rng.choice([4, 5, 6]), rng.choice([4, 5, 6])
        dZ = rng.choice([4, 5, 6])
        ns = rng.randint(0, 6)
        E = gen(dX, dY, dZ, ns, rng)
        if E is None: continue
        V = ['X', 'Y', 'Z'] + list(range(ns))
        if not cuts_ok(V, E): continue
        zed = [i for i, (a, b) in enumerate(E) if 'Z' in (a, b)]
        bad = []
        for e1, e2 in itertools.combinations(zed, 2):
            if not both_child_path(E, e1, e2): bad.append((e1, e2))
        key = (dX, dY, dZ); stats[key][0] += 1
        if bad:
            stats[key][1] += 1
            if len(examples) < 5: examples.append((key, ns, E, bad, len(zed)))
    tot = sum(v[0] for v in stats.values()); badg = sum(v[1] for v in stats.values())
    print(f"valid quotients: {tot}; with >=1 pair lacking a both-child route: {badg}")
    for k in sorted(stats): print(k, stats[k])
    for ex in examples:
        print("EXAMPLE", ex[0], "singletons", ex[1], "Zdeg", ex[4]); print(" E =", ex[2]); print(" bad pairs:", ex[3])

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 200000)
