#!/usr/bin/env python3
"""C12-1 mixed-scale adversary hosts for the Comb Lemma builder (comb_check.py).
Hosts: (W) hex wall r x r, every edge subdivided into a path of length s, all degree-2
vertices paired by a random perfect matching ("far decorations", cubic overall);
(T) tube: hex wall rolled into a cylinder of circumference c, length L, with exits
(deleted third edges) at density 1/lam.  Usage: python3 -I mixed_hosts.py
"""
import random, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import networkx as nx
import comb_check as cc

def subdivided_wall(r, s, rng):
    W = nx.convert_node_labels_to_integers(nx.hexagonal_lattice_graph(r, r))
    G = nx.Graph(); nxt = W.number_of_nodes(); G.add_nodes_from(W.nodes())
    for u, v in W.edges():
        prev = u
        for _ in range(s - 1):
            G.add_edge(prev, nxt); prev = nxt; nxt += 1
        G.add_edge(prev, v)
    stubs = [v for v in G if G.degree(v) == 2]
    rng.shuffle(stubs)
    if len(stubs) % 2: stubs.pop()
    for i in range(0, len(stubs), 2):
        a, b = stubs[i], stubs[i + 1]
        if not G.has_edge(a, b): G.add_edge(a, b)
    return G

def tube(c, L, lam, rng):
    G = nx.convert_node_labels_to_integers(nx.hexagonal_lattice_graph(L, c, periodic=False))
    # roll: connect leftmost and rightmost degree-2 vertices in matching rows
    deg2 = [v for v in G if G.degree(v) == 2]
    rng.shuffle(deg2)
    for i in range(0, len(deg2) - 1, 2):
        a, b = deg2[i], deg2[i + 1]
        if not G.has_edge(a, b) and rng.random() < 0.5: G.add_edge(a, b)
    # exits: delete one edge at density 1/lam (degree-3 vertices become ports)
    for v in list(G):
        if G.degree(v) == 3 and rng.random() < 1.0 / lam:
            u = rng.choice(list(G[v])); G.remove_edge(v, u)
    return G

def run(G, name, rng, tries=6):
    tried = met = ok = 0
    for t in range(tries):
        for m in (8, 16, 24, 40):
            inst = cc.comb_instance(G, rng, m, a_cap=60)
            if inst is None: continue
            tried += 1
            ds = [s[3] for s in inst['segs'] if s[0] == 'pocket']
            W = sum(ds); g, a = inst['g'], inst['a']
            O0 = sum(len(s[1]) - 1 for s in inst['segs'])
            Pl = len(inst['P']) - 1; L = len(inst['C'])
            sv = [i + d for i, d, _ in inst['pos']]
            Lam = Pl + O0 + min(sv); Lam2 = Pl + O0 + max(sv) + W
            if W >= g + a - 1 and (1 in ds or nx.is_bipartite(G)) and L + W >= Pl + O0 + 3 * g + 2 * a - 2:
                met += 1
                p = cc.pow2_in(Lam, Lam2); assert p is not None
                assert cc.explicit_cycle(G, inst, p); ok += 1
    print(f"{name:34s} n={G.number_of_nodes():6d} configs={tried:3d} met={met:3d} verified={ok:3d}", flush=True)
    return tried, met, ok

if __name__ == '__main__':
    rng = random.Random(11)
    tot = [0, 0, 0]
    for (r, s) in ((12, 3), (16, 3), (20, 3), (16, 4), (20, 2)):
        G = subdivided_wall(r, s, rng)
        x = run(G, f"subdiv wall r={r} s={s} +matching", rng)
        tot = [a + b for a, b in zip(tot, x)]
    for (c, L, lam) in ((8, 120, 50), (12, 160, 50), (16, 200, 100)):
        G = tube(c, L, lam, rng)
        x = run(G, f"tube c={c} L={L} exits 1/{lam}", rng)
        tot = [a + b for a, b in zip(tot, x)]
    print("totals configs/met/verified:", tot)
    print("ASSERTS PASSED")
