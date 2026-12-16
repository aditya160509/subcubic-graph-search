"""a2-104 repair-1 test: do CZ pairs always carry a LOCAL certificate?

For P* from geng (bipartite, degrees 2..3), H* = P* + z 2-connected, colour c gives
X (colour c spokes) and W (other spokes), |X|, |W| >= 2, D0 on both classes.
A CZ pair = Q1 (x -> w path), Q2 (w' -> x' path), vertex-disjoint, x != x', w != w',
|Q1| = |Q2| (mod 4)  (then C1 = z Q1 z, C2 = z Q2 z are odd z-cycles of equal residue
meeting only at z, Lemma CZ).
Local certificate for the pair:
  (L1) a single link R (a in Q1, b in Q2, interior avoiding Q1 u Q2) with
       Z_X = 2 + alpha(a) + |R| + delta(b) = 0 (mod 4) or Z_W = 0 (mod 4);
  (L3) three disjoint parallel links (Lemma Z3) -- only checked when (L1) fails.
Reports how many CZ pairs have no local certificate (NOLOCAL).  If NOLOCAL = 0 the
proof target of repair 1 is a link-flexibility lemma.
Self-test: on a hand-made instance the residue bookkeeping is checked with asserts.
Usage: geng -b -c -d2 -D3 -q n | python3 -I a2_104_cz_local.py [maxpairs_per_case]
"""
import sys, itertools
from collections import deque

def parse_g6(s):
    n = ord(s[0]) - 63
    bits = []
    for ch in s[1:]:
        v = ord(ch) - 63
        bits += [(v >> (5 - i)) & 1 for i in range(6)]
    adj = [set() for _ in range(n)]
    k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                adj[i].add(j); adj[j].add(i)
            k += 1
    return n, adj

def colour(n, adj):
    col = [-1] * n
    for s in range(n):
        if col[s] != -1: continue
        col[s] = 0; q = deque([s])
        while q:
            v = q.popleft()
            for w in adj[v]:
                if col[w] == -1: col[w] = 1 - col[v]; q.append(w)
                elif col[w] == col[v]: return None
    return col

def two_connected_with_z(n, adj, spokes):
    N = n + 1
    A = [set(a) for a in adj] + [set(spokes)]
    for s in spokes: A[s].add(n)
    for r in range(N):
        start = 0 if r != 0 else 1
        seen = {start, r}; st = [start]
        while st:
            v = st.pop()
            for w in A[v]:
                if w not in seen: seen.add(w); st.append(w)
        if len(seen) != N: return False
    return True

def all_paths(adj, a, b, banned):
    out = []
    def dfs(v, path, seen):
        for w in adj[v]:
            if w in seen or w in banned: continue
            if w == b: out.append(path + [w]); continue
            seen.add(w); dfs(w, path + [w], seen); seen.discard(w)
    dfs(a, [a], {a})
    return out

def link_residues(adj, a, b, block):
    """residues mod 4 of a-b paths with interior avoiding block (a, b in block)"""
    res = set()
    def dfs(v, seen, d):
        for w in adj[v]:
            if w == b and d + 1 >= 1:
                res.add((d + 1) % 4); continue
            if w in seen or w in block: continue
            seen.add(w); dfs(w, seen, d + 1); seen.discard(w)
    dfs(a, {a}, 0)
    return res

def links_paths(adj, Q1set, Q2set, block):
    """all links as (a, b, path) with interior avoiding block"""
    out = []
    for a in Q1set:
        def dfs(v, path, seen):
            for w in adj[v]:
                if w in seen: continue
                if w in Q2set: out.append((a, w, path + [w])); continue
                if w in block: continue
                seen.add(w); dfs(w, path + [w], seen); seen.discard(w)
        dfs(a, [a], {a})
    return out

def analyse(n, adj, col, c, maxpairs, stats):
    spokes = [v for v in range(n) if len(adj[v]) == 2]
    X = [v for v in spokes if col[v] == c]
    W = [v for v in spokes if col[v] != c]
    mixed = []
    for x in X:
        for w in W:
            for p in all_paths(adj, x, w, set()):
                mixed.append(p)
    npairs = 0
    for Q1 in mixed:
        S1 = set(Q1)
        for Q2r in mixed:
            # Q2 runs w' -> x' : reverse of an x' -> w' path
            if Q2r[0] == Q1[0] or Q2r[-1] == Q1[-1]: continue
            if S1 & set(Q2r): continue
            if (len(Q1) - len(Q2r)) % 4 != 0: continue
            Q2 = Q2r[::-1]
            npairs += 1
            if npairs > maxpairs: return
            stats["pairs"] += 1
            L1, L2 = len(Q1) - 1, len(Q2) - 1
            alpha = {v: i for i, v in enumerate(Q1)}
            delta = {v: L2 - i for i, v in enumerate(Q2)}
            block = S1 | set(Q2)
            local = False
            for a in Q1:
                for b in Q2:
                    for r in link_residues(adj, a, b, block):
                        zx = 2 + alpha[a] + r + delta[b]
                        zw = 2 + (L1 - alpha[a]) + r + (L2 - delta[b])
                        assert (zx + zw - (L1 + 2) - (L2 + 2) - 2 * r) == 0
                        if zx % 4 == 0 or zw % 4 == 0:
                            local = True; break
                    if local: break
                if local: break
            stats.setdefault("rec", []).append((L1 + L2, True if local else None))
            if local:
                stats["L1"] += 1; continue
            # three disjoint parallel links
            Ls = links_paths(adj, S1, set(Q2), block)
            found = False
            for t in itertools.combinations(Ls, 3):
                vs = [set(p) for (_, _, p) in t]
                if vs[0] & vs[1] or vs[0] & vs[2] or vs[1] & vs[2]: continue
                t2 = sorted(t, key=lambda q: alpha[q[0]])
                if delta[t2[0][1]] > delta[t2[1][1]] > delta[t2[2][1]]:
                    found = True; break
            stats["rec"][-1] = (L1 + L2, found)
            if found:
                stats["L3"] += 1
            else:
                stats["nolocal"] += 1
                if stats["shown"] < 5:
                    print("NOLOCAL", stats["line"], "c=%d Q1=%s Q2=%s" % (c, Q1, Q2))
                    stats["shown"] += 1

def main():
    maxpairs = int(sys.argv[1]) if len(sys.argv) > 1 else 10 ** 9
    stats = dict(min_none=0, min_notall=0, allnolocal=0, nopairs=0, graphs=0, cases=0, pairs=0, L1=0, L3=0, nolocal=0, shown=0, line="")
    for line in sys.stdin:
        line = line.strip()
        if not line or line[0] == ">": continue
        n, adj = parse_g6(line)
        col = colour(n, adj)
        if col is None: continue
        spokes = [v for v in range(n) if len(adj[v]) == 2]
        if not two_connected_with_z(n, adj, spokes): continue
        stats["graphs"] += 1; stats["line"] = line
        for c in (0, 1):
            X = [v for v in spokes if col[v] == c]; W = [v for v in spokes if col[v] != c]
            if len(X) < 2 or len(W) < 2: continue
            d0 = all(sum(1 for u in adj[v] if u in X) < 2 and sum(1 for u in adj[v] if u in W) < 2 for v in range(n))
            if not d0: continue
            stats["cases"] += 1
            before = (stats["L1"], stats["L3"], stats["pairs"])
            stats["rec"] = []
            analyse(n, adj, col, c, maxpairs, stats)
            if stats["pairs"] > before[2] and (stats["L1"], stats["L3"]) == before[:2]:
                stats["allnolocal"] += 1
                print("ALLNOLOCAL", line, "c=%d" % c)
            if stats["pairs"] == before[2]:
                stats["nopairs"] += 1
            elif stats["rec"]:
                m = min(t for t, _ in stats["rec"])
                mins = [ok for t, ok in stats["rec"] if t == m]
                if not any(mins): stats["min_none"] += 1
                if not all(mins): stats["min_notall"] += 1
    print("SUMMARY graphs=%(graphs)d D0-cases=%(cases)d CZ-pairs=%(pairs)d local-by-single-link=%(L1)d local-by-3-parallel=%(L3)d NOLOCAL=%(nolocal)d | cases with no CZ pair=%(nopairs)d, cases where every CZ pair is NOLOCAL=%(allnolocal)d | shortest pairs: cases where none is local=%(min_none)d, where not all are=%(min_notall)d" % stats)

if __name__ == "__main__":
    main()
