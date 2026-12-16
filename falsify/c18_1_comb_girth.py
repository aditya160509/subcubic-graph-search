"""C18-1 falsification run: does (OR_2) / (COMB) hold on idealized worlds of LARGE girth?
Builds random worlds (T tiles, each on 3 distinct stretches), raises the girth of G_phys to >= g by
local position swaps, then asks SAT whether some perfect matching has every omitted run <= 2.
A world with r* >= 3 is printed in full (it is a candidate obstruction for main A).
Usage: python3 -I c18_1_comb_girth.py SEED T NST G COUNT
Self-test: the BFS girth routine agrees with networkx girth on small worlds.
"""
import importlib.util
import os
import random
import sys
import time
from collections import deque

import networkx as nx

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('ann', os.path.join(HERE, 'c17_1_p11_or_anneal.py'))
ann = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ann)


def adj(st, T):
    A = {}
    def add(u, v):
        A.setdefault(u, []).append(v); A.setdefault(v, []).append(u)
    for s, cyc in enumerate(st):
        L = len(cyc)
        for i, t in enumerate(cyc):
            add(('t', t), ('s', s, i))
            add(('s', s, i), ('s', s, (i + 1) % L))
    return A


def short_cycle_at(A, root, g):
    """True if some cycle of length < g passes within BFS of root (detects any cycle < g through root's ball)."""
    par = {root: None}; dist = {root: 0}; q = deque([root])
    while q:
        u = q.popleft()
        if 2 * dist[u] + 1 >= g:
            continue
        for w in A[u]:
            if w == par[u]:
                continue
            if w in dist:
                if dist[u] + dist[w] + 1 < g:
                    return True
                continue
            par[w] = u; dist[w] = dist[u] + 1; q.append(w)
    return False


def girth_bfs(A):
    best = 10 ** 9
    for r in A:
        par = {r: None}; dist = {r: 0}; q = deque([r])
        while q:
            u = q.popleft()
            for w in A[u]:
                if w == par[u]:
                    continue
                if w in dist:
                    best = min(best, dist[u] + dist[w] + 1)
                    continue
                par[w] = u; dist[w] = dist[u] + 1; q.append(w)
    return best


def raise_girth(rng, st, T, g, tmax):
    t0 = time.time()
    while time.time() - t0 < tmax:
        A = adj(st, T)
        bad = [t for t in range(T) if short_cycle_at(A, ('t', t), g)]
        if not bad:
            return st, True
        for t in bad[: max(1, len(bad) // 4)]:
            for _ in range(20):
                s1 = rng.randrange(len(st));
                if t not in st[s1]:
                    continue
                i = st[s1].index(t)
                s2 = rng.randrange(len(st)); j = rng.randrange(len(st[s2]))
                u = st[s2][j]
                if s1 == s2 or u in st[s1] or t in st[s2]:
                    continue
                st[s1][i], st[s2][j] = u, t
                break
    return st, False


def selftest():
    rng = random.Random(1)
    for _ in range(20):
        st = ann.random_world(rng, 8, 5)
        A = adj(st, 8)
        G = nx.Graph(); [G.add_edge(u, v) for u in A for v in A[u]]
        assert girth_bfs(A) == nx.girth(G), (girth_bfs(A), nx.girth(G))
    print('selftest ok')


def main():
    selftest()
    seed, T, nst, g, count = map(int, sys.argv[1:6])
    rng = random.Random(seed)
    worst = 0
    for k in range(count):
        st = ann.random_world(rng, T, nst)
        st, ok = raise_girth(rng, st, T, g, 600)
        if not ok or not ann.valid(st, T):
            print(f'world {k}: girth target {g} not reached, skipped', flush=True); continue
        A = adj(st, T)
        gg = girth_bfs(A) if T <= 400 else f'>={g}'
        r2 = ann.feasible(st, T, 2)
        r = 2 if r2 else ann.rstar(st, T)
        worst = max(worst, r)
        print(f'world {k}: T={T} nst={nst} girth={gg} rstar={r}', flush=True)
        if r >= 3:
            print('OBSTRUCTION', st, flush=True)
    print(f'SUMMARY seed={seed} T={T} g={g} worst_rstar={worst}')


if __name__ == '__main__':
    main()
