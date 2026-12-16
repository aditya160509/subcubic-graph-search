"""C17-1 pass 11 (OR): adversarial annealing over idealized worlds.

World: T tiles; stretch cycles = lists of tiles (position i = one sea vertex attached to that tile);
every tile on exactly 3 distinct stretches; stretch length >= 3; G_phys 3-edge-connected (networkx).
r*(world) := min over perfect matchings N of G_phys of the max omitted run (and no stretch entirely omitted).
Computed exactly by SAT (pysat): vars o[t,s] (tile t omits on stretch s), m[s,p] (stretch edge p..p+1 in N);
at every sea position exactly one of m[s,p-1], m[s,p], o[t(p),s]; per tile exactly one o; window clauses.
Annealing maximises (r*, number of length-r* runs forced by MaxSAT), T <= 20.
Self-tests: SAT r* equals the exhaustive p3 search on random small worlds; Lemma R1 rigidity on ladders.
"""
import importlib.util
import os
import random
import sys
import time

import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.examples.rc2 import RC2
from pysat.formula import WCNF, IDPool
from pysat.solvers import Cadical153

HERE = os.path.dirname(os.path.abspath(__file__))


def gphys(st, T):
    G = nx.MultiGraph()
    for s, cyc in enumerate(st):
        L = len(cyc)
        for i, t in enumerate(cyc):
            G.add_edge(('t', t), ('s', s, i))
            G.add_edge(('s', s, i), ('s', s, (i + 1) % L))
    return G


def valid(st, T):
    inc = [[] for _ in range(T)]
    for s, cyc in enumerate(st):
        if len(cyc) < 3:
            return False
        for t in cyc:
            inc[t].append(s)
    if any(len(x) != 3 or len(set(x)) != 3 for x in inc):
        return False
    G = nx.Graph(gphys(st, T))  # simple: L >= 3 and distinct tiles per stretch => no parallel edges
    return nx.is_connected(G) and nx.edge_connectivity(G) >= 3


def base_cnf(st, T, pool):
    cl = []
    tiles = [[] for _ in range(T)]
    for s, cyc in enumerate(st):
        L = len(cyc)
        for p, t in enumerate(cyc):
            o = pool.id(('o', t, s))
            tiles[t].append(o)
            a, b = pool.id(('m', s, (p - 1) % L)), pool.id(('m', s, p))
            lits = [a, b, o]
            cl.append(lits)
            cl += [[-x, -y] for i, x in enumerate(lits) for y in lits[i + 1:]]
    for t in range(T):
        lits = tiles[t]
        cl.append(lits)
        cl += [[-x, -y] for i, x in enumerate(lits) for y in lits[i + 1:]]
    return cl


def window_clauses(st, r, pool):
    cl = []
    for s, cyc in enumerate(st):
        L = len(cyc)
        oms = [pool.id(('o', t, s)) for t in cyc]
        if L <= r:
            cl.append([-x for x in oms])
        else:
            for p in range(L):
                cl.append([-oms[(p + j) % L] for j in range(r + 1)])
    return cl


def feasible(st, T, r):
    pool = IDPool()
    cl = base_cnf(st, T, pool) + window_clauses(st, r, pool)
    with Cadical153(bootstrap_with=cl) as S:
        return S.solve()


def rstar(st, T):
    r = 1
    while not feasible(st, T, r):
        r += 1
    return r


def tight_count(st, T, r):
    """min number of omitted windows of length exactly r (fully omitted r consecutive), given max run <= r."""
    pool = IDPool()
    w = WCNF()
    for c in base_cnf(st, T, pool) + window_clauses(st, r, pool):
        w.append(c)
    for s, cyc in enumerate(st):
        L = len(cyc)
        if L <= r:
            continue
        oms = [pool.id(('o', t, s)) for t in cyc]
        for p in range(L):
            w.append([-oms[(p + j) % L] for j in range(r)], weight=1)
    with RC2(w) as m:
        m.compute()
        return m.cost


def random_world(rng, T, nst):
    while True:
        st = [[] for _ in range(nst)]
        for t in range(T):
            for s in rng.sample(range(nst), 3):
                st[s].append(t)
        for x in st:
            rng.shuffle(x)
        if valid(st, T):
            return st


def mutate(rng, st, T):
    st = [list(c) for c in st]
    k = rng.random()
    if k < 0.4:  # swap two positions (any stretches)
        s1, s2 = rng.randrange(len(st)), rng.randrange(len(st))
        i, j = rng.randrange(len(st[s1])), rng.randrange(len(st[s2]))
        st[s1][i], st[s2][j] = st[s2][j], st[s1][i]
    elif k < 0.7:  # reverse a segment
        s = rng.randrange(len(st))
        L = len(st[s])
        i, j = sorted(rng.sample(range(L), 2))
        st[s][i:j + 1] = st[s][i:j + 1][::-1]
    else:  # move a position to another stretch
        s1, s2 = rng.randrange(len(st)), rng.randrange(len(st))
        if s1 != s2 and len(st[s1]) > 3:
            t = st[s1].pop(rng.randrange(len(st[s1])))
            st[s2].insert(rng.randrange(len(st[s2]) + 1), t)
    return st


def score(st, T):
    r = rstar(st, T)
    return (r, tight_count(st, T, r))


def anneal(rng, T, nst, steps, deadline):
    st = random_world(rng, T, nst)
    cur = best = score(st, T)
    beststate = st
    temp = 1.0
    for it in range(steps):
        if time.time() > deadline:
            break
        nw = mutate(rng, st, T)
        if not valid(nw, T):
            continue
        sc = score(nw, T)
        d = (sc[0] - cur[0]) * 10 + (sc[1] - cur[1])
        if d >= 0 or rng.random() < pow(2.718, d / temp):
            st, cur = nw, sc
            if cur > best:
                best, beststate = cur, st
        temp = max(0.05, temp * 0.995)
    return best, beststate


def selftest():
    spec = importlib.util.spec_from_file_location("p3", os.path.join(HERE, "..", "caseC_v16", "c17_1_p3_or.py"))
    p3 = importlib.util.module_from_spec(spec)
    sys.path.insert(0, os.path.join(HERE, "..", "caseC_v16"))
    spec.loader.exec_module(p3)
    rng = random.Random(5)
    n = 0
    for T, nst in [(8, 3), (9, 4), (10, 4), (12, 5)]:
        for _ in range(6):
            st = random_world(rng, T, nst)
            v, capped = p3.min_maxrun(st, T)
            if capped:
                continue
            assert rstar(st, T) == v, (st, v)
            n += 1
    # Lemma R1: identical 3-rail ladder, T = 9 -> r* = 1; T = 10 -> r* = 2
    assert rstar([list(range(9))] * 3, 9) == 1
    assert rstar([list(range(10))] * 3, 10) == 2
    print("selftest OK: SAT r* = exhaustive r* on %d worlds; R1 ladders OK" % n, flush=True)


if __name__ == "__main__":
    t0 = time.time()
    selftest()
    rng = random.Random(2026)
    overall = {}
    for T, nst, budget in [(10, 4, 8), (12, 4, 10), (14, 5, 12), (16, 5, 14), (18, 6, 16), (20, 6, 20)]:
        res = []
        for run in range(2):
            best, w = anneal(rng, T, nst, 10 ** 6, time.time() + budget / 2)
            res.append(best)
            assert valid(w, T) and rstar(w, T) == best[0]
            overall[best[0]] = overall.get(best[0], 0) + 1
        print("T=%d stretches=%d: best (r*, #tight runs) found by annealing: %s" % (T, nst, res), flush=True)
    print("histogram of annealed max r*: %s" % overall)
    assert max(overall) >= 2
    print("total %.1fs" % (time.time() - t0))
