"""a2-108: SCZ+ test (every minimum-total CZ pair has an ear-local certificate).

Ear-local certificate of a CZ pair (Q1: x->w, Q2: w'->x'): a link R (Q1 to Q2, interior
avoiding Q1 u Q2) and at most one ear E (both ends on Q1, or both on Q2, interior avoiding
Q1 u Q2 u R) such that the small graph F = Q1 u Q2 u R u E contains a path of length
= 2 (mod 4) between x and x' or between w and w'.  (With E empty this is exactly the
one-link local certificate of a2-104; three parallel links are also kept as in a2-104.)
Reports, over minimum-total CZ pairs (exact minimum, as a2_108_scz_min.py):
  every_min_ok : cases where EVERY minimum pair has a certificate of this kind
  some_min_ok  : cases where SOME minimum pair has one
Self-test: the order-14 case M???E?oiF?@oD_D_? (c=0) has a minimum pair that is not
one-link local but is ear-local (asserted).
Usage: geng -b -c -d2 -D3 -q n | python3 -I a2_108_scz_ear.py a2_104_cz_local.py a2_108_scz_min.py
"""
import sys, itertools, importlib.util

spec = importlib.util.spec_from_file_location("czl", sys.argv[1])
czl = importlib.util.module_from_spec(spec)
spec.loader.exec_module(czl)
spec2 = importlib.util.spec_from_file_location("smin", sys.argv[2])
sm = importlib.util.module_from_spec(spec2)
spec2.loader.exec_module(sm)


def inner_paths(adj, a, b, block):
    """all paths a -> b with interior avoiding block (a, b may be in block)."""
    out = []
    path = [a]
    seen = {a}

    def dfs(u):
        for v in adj[u]:
            if v == b and len(path) >= 1 and not (u == a and v == b and False):
                out.append(path + [b])
            elif v not in block and v not in seen:
                seen.add(v)
                path.append(v)
                dfs(v)
                path.pop()
                seen.discard(v)

    dfs(a)
    return [p for p in out if len(p) >= 2]


def residues_in(F, s, t):
    res = set()
    seen = {s}

    def dfs(u, L):
        for v in F[u]:
            if v == t:
                res.add((L + 1) % 4)
            elif v not in seen:
                seen.add(v)
                dfs(v, L + 1)
                seen.discard(v)

    dfs(s, 0)
    return res


def cert_in(edges, x, x2, w, w2):
    F = {}
    for (u, v) in edges:
        F.setdefault(u, set()).add(v)
        F.setdefault(v, set()).add(u)
    for (s, t) in ((x, x2), (w, w2)):
        if s in F and t in F and 2 in residues_in(F, s, t):
            return True
    return False


def path_edges(p):
    return [(p[i], p[i + 1]) for i in range(len(p) - 1)]


def ear_local(adj, Q1, Q2):
    x, w = Q1[0], Q1[-1]
    w2, x2 = Q2[0], Q2[-1]
    S1, S2 = set(Q1), set(Q2)
    block = S1 | S2
    base = path_edges(Q1) + path_edges(Q2)
    links = []
    for a in Q1:
        for b in Q2:
            for R in inner_paths(adj, a, b, block):
                if len(R) == 2 and R[0] in S1 and R[1] in S2:
                    links.append(R)
                elif len(R) > 2:
                    links.append(R)
    # dedupe (a 1-edge link appears once per orientation choice anyway)
    for R in links:
        if cert_in(base + path_edges(R), x, x2, w, w2):
            return 1
    for R in links:
        blk = block | set(R)
        for Q in (Q1, Q2):
            for i in range(len(Q)):
                for j in range(i + 1, len(Q)):
                    for E in inner_paths(adj, Q[i], Q[j], blk):
                        if len(E) == 2 and j == i + 1:
                            continue  # the path edge itself
                        if cert_in(base + path_edges(R) + path_edges(E), x, x2, w, w2):
                            return 2
    return 0


def minimum_pairs(adj, X, W):
    paths = []
    for x in X:
        for w in W:
            for p in czl.all_paths(adj, x, w, set()):
                paths.append((len(p) - 1, p, set(p)))
    paths.sort(key=lambda t: t[0])
    best, mins = None, []
    minlen = paths[0][0] if paths else 0
    for (l1, p1, s1) in paths:
        if best is not None and l1 + minlen > best:
            break
        for (l2, p2, s2) in paths:
            if best is not None and l1 + l2 > best:
                break
            if p2[0] == p1[0] or p2[-1] == p1[-1] or (l1 - l2) % 4 or (s1 & s2):
                continue
            if best is None or l1 + l2 < best:
                best, mins = l1 + l2, []
            mins.append((p1, p2[::-1]))
    return mins


def selftest():
    n, adj = czl.parse_g6("M???E?oiF?@oD_D_?")
    Q1, Q2 = [1, 10, 0, 7], [8, 2, 9, 4]
    assert sm.is_local(adj, Q1, Q2) == 0
    assert ear_local(adj, Q1, Q2) == 2
    print("selftest ok")


def main():
    selftest()
    st = dict(graphs=0, cases=0, nopairs=0, minpairs=0, link_ok=0, ear_ok=0, none=0,
              every_min_ok=0, some_min_ok=0)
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
            mins = minimum_pairs(adj, X, W)
            if not mins:
                st['nopairs'] += 1
                continue
            res = []
            for (Q1, Q2) in mins:
                r = ear_local(adj, Q1, Q2)
                if r == 0 and sm.is_local(adj, Q1, Q2) == 3:
                    r = 3
                res.append(r)
            st['minpairs'] += len(res)
            st['link_ok'] += res.count(1)
            st['ear_ok'] += res.count(2)
            st['none'] += res.count(0)
            if all(res):
                st['every_min_ok'] += 1
            else:
                k = res.index(0)
                print("NOTEVERY", line, "c=%d" % c, mins[k])
            if any(res):
                st['some_min_ok'] += 1
            else:
                print("NONE", line, "c=%d" % c)
    print("SUMMARY " + " ".join("%s=%d" % kv for kv in st.items()))


if __name__ == "__main__":
    main()
