#!/usr/bin/env python3
"""C12-4 check for the Comb Lemma (status/CASE_C_V12_C12_4_COMB_LEMMA.md).

Part A (arithmetic): random instances of the covering statement (Lemma 1, step 2-3),
brute-force the set of totals and assert it contains every integer (every even integer)
of [Lam, Lam'] and a power of two when (iv) holds.
Part B (graphs): build comb configurations greedily in plain random cubic graphs and in
hexagonal walls, compute the guaranteed power-of-two length, rebuild ONE explicit cycle
of that length and assert it is a simple cycle of the graph.
Usage: python3 -I comb_check.py [nB]  (default nB=40)
"""
import random, sys, itertools, os
import networkx as nx

def pow2_in(lo, hi):
    p = 4
    while p < lo: p *= 2
    return p if p <= hi else None

# ---------------- Part A: arithmetic ----------------
def subset_sums(ds):
    s = {0}
    for d in ds: s |= {v + d for v in s}
    return s

def partA(trials=4000, rng=random.Random(1)):
    hits = 0
    for _ in range(trials):
        g = rng.randint(1, 6); a = rng.randint(1, 6)
        L = rng.randint(3, 120)
        pos = []; i = rng.randint(1, g)
        while i <= L - 1:
            pos.append(i); i += rng.randint(1, g)
        if not pos or L - pos[-1] > g: continue
        depth = {i: rng.randint(1, a) for i in pos}
        bip = rng.random() < 0.3
        m = rng.randint(0, 14)
        ds = [2] * m if bip else [rng.choice([1, 2]) for _ in range(m)]
        if not bip and m and 1 not in ds: ds[0] = 1
        W = sum(ds); P = rng.randint(1, 20); O0 = rng.randint(m, 3 * m + 2)
        if bip:  # all totals must share one parity; force it as a bipartite graph would
            par = (P + O0 + pos[0] + depth[pos[0]]) % 2
            depth = {i: (depth[i] if (P + O0 + i + depth[i]) % 2 == par else (depth[i] % a) + 1) for i in pos}
            if any((P + O0 + i + depth[i]) % 2 != par for i in pos): continue
            if par == 1: continue  # odd-parity totals: lemma needs even, a bipartite graph gives even
        S = subset_sums(ds)
        tot = {P + O0 + i + depth[i] + s for i in pos for s in S}
        smin = min(i + depth[i] for i in pos); smax = max(i + depth[i] for i in pos)
        Lam, Lam2 = P + O0 + smin, P + O0 + smax + W
        if W >= g + a - 1:
            step = 2 if bip else 1
            for v in range(Lam, Lam2 + 1, step):
                assert v in tot, ("gap", g, a, L, pos, depth, ds, v)
            if L + W >= P + O0 + 3 * g + 2 * a - 2 and Lam >= 3:
                p = pow2_in(Lam, Lam2)
                assert p is not None and p in tot, ("no power", Lam, Lam2)
                hits += 1
    return hits

# ---------------- Part B: graphs ----------------
def path_to(par, u):
    out = []
    while u is not None:
        out.append(u); u = par[u]
    return out  # u ... v

def cyc_through(G, v, banned, cap=40):
    """Return cycle as list [v, ..., ] (closed implicitly) through v avoiding banned."""
    from collections import deque
    par = {v: None}; root = {v: None}; dq = deque()
    for u in G[v]:
        if u in banned: continue
        par[u] = v; root[u] = u; dq.append(u)
    while dq:
        u = dq.popleft()
        for w in G[u]:
            if w in banned or w == v or w == par[u]: continue
            if w in par:
                if root[w] != root[u]:
                    p1 = path_to(par, u)  # u..v
                    p2 = path_to(par, w)  # w..v
                    cyc = list(reversed(p1)) + p2[:-1]  # v..u, w..(child of v)
                    if len(cyc) <= cap and len(set(cyc)) == len(cyc): return cyc
                continue
            par[w] = u; root[w] = root[u]; dq.append(w)
    return None

def bfs_path(G, srcs, targets, banned, maxd=10**9):
    from collections import deque
    par = {s: None for s in srcs}; dq = deque((s, 0) for s in srcs)
    while dq:
        u, d = dq.popleft()
        if u in targets: return path_to(par, u)[::-1]
        if d >= maxd: continue
        for w in G[u]:
            if w in banned or w in par: continue
            par[w] = u; dq.append((w, d + 1))
    return None

def thread(G, x, m, banned, rng):
    """Greedy threaded bank from x: returns (O_segments, used, end) or None.
    O_segments: list of ('path', [..]) and ('pocket', short_arc, long_arc, delta)."""
    used = set(banned) | {x}; cur = x; segs = []; nodd = 0
    for k in range(m):
        # nearest vertex p (off used) on a short cycle avoiding used; enter p via its off-cycle edge
        from collections import deque
        par = {cur: None}; dq = deque([cur]); found = None
        while dq and found is None:
            u = dq.popleft()
            for w in G[u]:
                if w in used or w in par: continue
                par[w] = u
                ban = used | set(path_to(par, u))
                cyc = cyc_through(G, w, ban - {w}, cap=24)
                if cyc is not None and par[w] not in cyc:
                    ell = len(cyc)
                    want_odd = (nodd == 0)
                    # exit q near antipodal, its off-cycle neighbour free
                    cand = []
                    for j in range(1, ell):
                        q = cyc[j]; arcs = (j, ell - j)
                        dlt = abs(arcs[0] - arcs[1])
                        if dlt not in (1, 2): continue
                        offs = [z for z in G[q] if z not in cyc]
                        if len(offs) != 1: continue
                        z = offs[0]
                        if z in used or z in par or z in ban: continue
                        cand.append((dlt, j, z))
                    offp = [z for z in G[w] if z not in cyc]
                    if cand and len(offp) == 1 and offp[0] == par[w]:
                        cand.sort(key=lambda t: (-(t[0] == 1) if want_odd else 0))
                        found = (w, cyc, cand[0]); break
                dq.append(w)
        if found is None: return None
        p, cyc, (dlt, j, z) = found
        conn = path_to(par, p)[::-1]  # cur .. p
        segs.append(('path', conn))
        ell = len(cyc)
        arc1 = cyc[:j + 1]; arc2 = [cyc[0]] + cyc[j:][::-1]
        short, long_ = (arc1, arc2) if len(arc1) <= len(arc2) else (arc2, arc1)
        segs.append(('pocket', short, long_, dlt))
        if dlt == 1: nodd += 1
        used |= set(conn) | set(cyc)
        segs.append(('path', [cyc[j], z])); used.add(z); cur = z
    return segs, used, cur

def long_cycle(G, banned, rng, tries=30, target=None):
    H = G.subgraph([v for v in G if v not in banned])
    best = None
    nodes = list(H.nodes())
    for _ in range(tries):
        s = rng.choice(nodes)
        depth = {s: 0}; par = {s: None}; stack = [(s, iter(sorted(H[s], key=lambda _: rng.random())))]
        while stack:
            u, it = stack[-1]
            nxt = next(it, None)
            if nxt is None: stack.pop(); continue
            if nxt not in depth:
                depth[nxt] = depth[u] + 1; par[nxt] = u
                stack.append((nxt, iter(sorted(H[nxt], key=lambda _: rng.random()))))
            elif nxt != par[u] and depth[nxt] < depth[u] - 1:
                ln = depth[u] - depth[nxt] + 1
                better = (best is None or ln > len(best)) if target is None else \
                    (ln >= target and (best is None or len(best) < target or ln < len(best))) or (best is not None and len(best) < target and ln > len(best)) or best is None
                if better:
                    cyc = []; w = u
                    while w != nxt: cyc.append(w); w = par[w]
                    cyc.append(nxt); best = cyc
    return best

def comb_instance(G, rng, m, a_cap, target_mult=2):
    nodes = list(G.nodes())
    x = rng.choice(nodes)
    th = thread(G, x, m, set(), rng)
    if th is None: return None
    segs, usedO, y = th
    # O must end at y; y's remaining edges are used for P. O vertex set = usedO
    Ob = set(usedO) - {y}
    O0 = sum(len(s[1]) - 1 for s in segs)
    C = long_cycle(G, Ob | {y, x}, rng, target=target_mult * (O0 + 2 * a_cap))
    if C is None or len(C) < 10: return None
    Cs = set(C)
    P = bfs_path(G, [y], Cs, Ob | {x})
    if P is None: return None
    c0 = P[-1]; k0 = C.index(c0); C = C[k0:] + C[:k0]  # c_0 = c0
    banned = Ob | Cs | set(P)
    # BFS tree from x in G - banned, depth <= a_cap - 1
    from collections import deque
    par = {x: None}; dep = {x: 0}; dq = deque([x])
    while dq:
        u = dq.popleft()
        if dep[u] >= a_cap - 1: continue
        for w in G[u]:
            if w in banned or w in par: continue
            par[w] = u; dep[w] = dep[u] + 1; dq.append(w)
    best = None
    for direction in (1, -1):
        Cd = [C[0]] + (C[1:] if direction == 1 else C[1:][::-1])
        pos = []
        for i in range(1, len(Cd)):
            u = [w for w in G[Cd[i]] if w in par and w not in Cs]
            if u:
                uu = min(u, key=lambda w: dep[w]); pos.append((i, dep[uu] + 1, uu))
        if not pos: continue
        gaps = [pos[0][0]] + [pos[k + 1][0] - pos[k][0] for k in range(len(pos) - 1)] + [len(Cd) - pos[-1][0]]
        g = max(gaps); a = max(d for _, d, _ in pos)
        cand = (Cd, pos, g, a)
        if best is None or g < best[2]: best = cand
    if best is None: return None
    Cd, pos, g, a = best
    return dict(x=x, y=y, segs=segs, C=Cd, P=P, par=par, pos=pos, g=g, a=a)

def explicit_cycle(G, inst, target):
    segs = inst['segs']; pockets = [s for s in segs if s[0] == 'pocket']
    O0 = 0
    for s in segs:
        O0 += (len(s[1]) - 1)
    ds = [s[3] for s in pockets]
    P = inst['P']; C = inst['C']; par = inst['par']
    for (i, d, u) in inst['pos']:
        need = target - (len(P) - 1) - i - d - O0
        # choose a subset of ds summing to need (greedy is exact: ones and twos)
        if need < 0 or need > sum(ds): continue
        if need % 2 == 1 and 1 not in ds: continue
        ones = [k for k, v in enumerate(ds) if v == 1]; twos = [k for k, v in enumerate(ds) if v == 2]
        pick = set(); r = need
        if r % 2 == 1: pick.add(ones[0]); r -= 1
        for k in twos:
            if r >= 2: pick.add(k); r -= 2
        for k in ones:
            if r >= 1 and k not in pick: pick.add(k); r -= 1
        if r: continue
        # build: y -P-> c0 -C-> c_i -T-> x -O-> y
        seq = list(P) + C[1:i + 1]
        tp = path_to(par, u)  # u .. x
        seq += tp
        pi = 0
        for s in segs:
            if s[0] == 'path': part = s[1]
            else:
                part = s[2] if pi in pick else s[1]; pi += 1
            seq += part[1:]
        assert seq[0] == inst['y'] and seq[-1] == inst['y']
        cyc = seq[:-1]
        assert len(set(cyc)) == len(cyc), "not simple"
        for k in range(len(cyc)):
            assert G.has_edge(cyc[k], cyc[(k + 1) % len(cyc)]), "missing edge"
        assert len(cyc) == target, (len(cyc), target)
        return True
    return False

def partB(nB, rng):
    rows = []
    hosts = []
    for h in range(nB):
        n = rng.choice([int(v) for v in os.environ.get('COMB_NS', '800,1600,3200').split(',')])
        hosts.append(('random', n, nx.random_regular_graph(3, n, seed=rng.randrange(10**9))))
    for r in ([int(v) for v in os.environ['COMB_HEX'].split(',')] if os.environ.get('COMB_HEX') else (20, 30, 40)):
        hosts.append(('hex', r, nx.convert_node_labels_to_integers(nx.hexagonal_lattice_graph(r, r))))
    for kind, n, G in hosts:
        ok = 0; met = 0; tried = 0
        for t in range(6):
            for m in (8, 16, 24, 40):
                inst = comb_instance(G, rng, m, a_cap=40)
                if inst is None: continue
                tried += 1
                ds = [s[3] for s in inst['segs'] if s[0] == 'pocket']
                W = sum(ds); g, a = inst['g'], inst['a']
                O0 = sum(len(s[1]) - 1 for s in inst['segs'])
                Pl = len(inst['P']) - 1; L = len(inst['C'])
                svals = [i + d for i, d, _ in inst['pos']]
                Lam = Pl + O0 + min(svals); Lam2 = Pl + O0 + max(svals) + W
                odd = 1 in ds; bip = nx.is_bipartite(G)
                if W >= g + a - 1 and (odd or bip) and L + W >= Pl + O0 + 3 * g + 2 * a - 2:
                    met += 1
                    p = pow2_in(Lam, Lam2)
                    assert p is not None
                    assert explicit_cycle(G, inst, p), "lemma claim not realised"
                    ok += 1
        rows.append((kind, n, tried, met, ok))
        print(f"{kind:7s} n={n:5d} configs={tried:3d} (iv)+(F) met={met:3d} explicit power cycles verified={ok:3d}", flush=True)
    return rows

if __name__ == '__main__':
    nB = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    hA = partA()
    print(f"Part A: arithmetic covering asserted on all instances; power-of-two hits {hA}")
    rows = partB(nB, random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 7))
    print("Part B totals:", sum(r[2] for r in rows), "configs,", sum(r[3] for r in rows), "met,", sum(r[4] for r in rows), "verified")
    print("ASSERTS PASSED")
