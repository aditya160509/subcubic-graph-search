"""a2-108: uncapped SCZ check (Conjecture SCZ, a2-104 section 4).

For each D0 case (as in a2_104_cz_local.py) list ALL x->w paths, find the minimum total
length L1 + L2 over all CZ pairs (Q1: x->w, Q2: w'->x', vertex-disjoint, x != x', w != w',
L1 = L2 mod 4), and test only the pairs of minimum total for a local certificate
(one link with Z_X or Z_W = 0 mod 4, or three disjoint parallel links).
SCZ fails in a case iff no minimum pair is local.  No cap: the minimum is exact.
Reuses parse_g6, colour, two_connected_with_z, all_paths, link_residues, links_paths
from a2_104_cz_local.py (loaded by file path, given as argv[1]).
Self-test: on the order-8 cases the result must agree with a2_104_cz_local.py
(which is uncapped there): 0 cases with no local minimum pair (asserted by the caller
via the log); plus an internal assert that every minimum pair is a valid CZ pair.
Usage: geng -b -c -d2 -D3 -q n | python3 -I a2_108_scz_min.py path/to/a2_104_cz_local.py
"""
import sys, itertools, importlib.util

spec = importlib.util.spec_from_file_location("czl", sys.argv[1])
czl = importlib.util.module_from_spec(spec)
spec.loader.exec_module(czl)


def is_local(adj, Q1, Q2):
    L1, L2 = len(Q1) - 1, len(Q2) - 1
    alpha = {v: i for i, v in enumerate(Q1)}
    delta = {v: L2 - i for i, v in enumerate(Q2)}
    block = set(Q1) | set(Q2)
    for a in Q1:
        for b in Q2:
            for r in czl.link_residues(adj, a, b, block):
                if (2 + alpha[a] + r + delta[b]) % 4 == 0:
                    return 1
                if (2 + (L1 - alpha[a]) + r + (L2 - delta[b])) % 4 == 0:
                    return 1
    Ls = czl.links_paths(adj, set(Q1), set(Q2), block)
    for t in itertools.combinations(Ls, 3):
        vs = [set(p) for (_, _, p) in t]
        if vs[0] & vs[1] or vs[0] & vs[2] or vs[1] & vs[2]:
            continue
        t2 = sorted(t, key=lambda q: alpha[q[0]])
        if delta[t2[0][1]] > delta[t2[1][1]] > delta[t2[2][1]]:
            return 3
    return 0


def main():
    st = dict(graphs=0, cases=0, nopairs=0, minpairs=0, minlocal=0, fail=0, notall=0)
    for line in sys.stdin:
        line = line.strip()
        if not line:
            continue
        n, adj = czl.parse_g6(line)
        col = czl.colour(n, adj)
        if col is None:
            continue
        spokes = [v for v in range(n) if len(adj[v]) == 2]
        if not czl.two_connected_with_z(n, adj, spokes):
            continue
        st['graphs'] += 1
        for c in (0, 1):
            X = [v for v in spokes if col[v] == c]
            W = [v for v in spokes if col[v] != c]
            if len(X) < 2 or len(W) < 2:
                continue
            if not all(sum(1 for u in adj[v] if u in X) < 2 and sum(1 for u in adj[v] if u in W) < 2 for v in range(n)):
                continue
            st['cases'] += 1
            paths = []
            for x in X:
                for w in W:
                    for p in czl.all_paths(adj, x, w, set()):
                        paths.append((len(p) - 1, p, set(p)))
            paths.sort(key=lambda t: t[0])
            best = None
            mins = []
            minlen = paths[0][0] if paths else 0
            for i, (l1, p1, s1) in enumerate(paths):
                if best is not None and l1 + minlen > best:
                    break
                for (l2, p2, s2) in paths:
                    if best is not None and l1 + l2 > best:
                        break
                    if p2[0] == p1[0] or p2[-1] == p1[-1]:
                        continue
                    if (l1 - l2) % 4 or (s1 & s2):
                        continue
                    if best is None or l1 + l2 < best:
                        best = l1 + l2
                        mins = []
                    mins.append((p1, p2[::-1]))
            if best is None:
                st['nopairs'] += 1
                continue
            res = []
            for (Q1, Q2) in mins:
                assert Q1[0] in X and Q1[-1] in W and Q2[0] in W and Q2[-1] in X
                assert not (set(Q1) & set(Q2)) and (len(Q1) - len(Q2)) % 4 == 0
                res.append(is_local(adj, Q1, Q2))
            st['minpairs'] += len(res)
            st['minlocal'] += sum(1 for r in res if r)
            if not any(res):
                st['fail'] += 1
                print("SCZFAIL", line, "c=%d" % c, mins[0])
            elif not all(res):
                st['notall'] += 1
    print("SUMMARY " + " ".join("%s=%d" % kv for kv in st.items()))


if __name__ == "__main__":
    main()
