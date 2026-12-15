import sys
import os
import itertools

SMS_DIR = os.environ.get("SMS_DIR", "/home/claude/tools/sms")
sys.path.insert(0, SMS_DIR)

from pysms.graph_builder import GraphEncodingBuilder

if not __debug__:
    raise SystemExit("Enable assertions")


def degree_counters(B, n, upto):
    cnt = []
    for u in range(n):
        lits = []
        for v in range(n):
            if v != u:
                lits.append(B.var_edge(u, v))
        cnt.append(B.counterFunction(lits, upto))
    return cnt


def build(n, mode, b):
    B = GraphEncodingBuilder(n)
    cnt = degree_counters(B, n, 4)
    lows = []
    hubs = []
    for u in range(n):
        B.append([cnt[u][1]])
        lows.append(-cnt[u][2])
        hubs.append(cnt[u][3])
    if mode == "sub":
        for u in range(n):
            B.append([-cnt[u][3]])
        if b == 0:
            for x in lows:
                B.append([-x])
        else:
            B.counterFunction(lows, b, atMost=b, atLeast=b)
    elif mode == "hub":
        B.counterFunction(lows, 3, atMost=3)
        B.append(hubs)
    else:
        raise SystemExit("mode must be sub or hub")
    return B


def brute_check(n, mode, b):
    import pycosat
    B = build(n, mode, b)
    clauses = []
    for c in B:
        clauses.append(list(c))
    count = 0
    nedge = n * (n - 1) // 2
    pairs = list(itertools.combinations(range(n), 2))
    for mask in range(1 << nedge):
        assum = []
        deg = [0] * n
        for k in range(nedge):
            u, v = pairs[k]
            lit = B.var_edge(u, v)
            if (mask >> k) & 1:
                assum.append(lit)
                deg[u] = deg[u] + 1
                deg[v] = deg[v] + 1
            else:
                assum.append(-lit)
        ok = True
        low = 0
        hub = 0
        for d in deg:
            if d < 2:
                ok = False
            if d == 2:
                low = low + 1
            if d >= 4:
                hub = hub + 1
        if mode == "sub":
            if hub > 0 or low != b:
                ok = False
        else:
            if low > 3 or hub == 0:
                ok = False
        units = []
        for x in assum:
            units.append([x])
        sat = pycosat.solve(clauses + units) != "UNSAT"
        assert sat == ok
        if ok:
            count = count + 1
    return count


def main():
    if sys.argv[1] == "selftest":
        c1 = brute_check(5, "sub", 2)
        c2 = brute_check(5, "hub", 3)
        c3 = brute_check(6, "sub", 0)
        print("encoder selftest OK", c1, c2, c3)
        return
    n = int(sys.argv[1])
    mode = sys.argv[2]
    b = int(sys.argv[3])
    out = sys.argv[4]
    B = build(n, mode, b)
    f = open(out, "w")
    B.print_dimacs(f)
    f.close()
    print("wrote", out, "vars", B.nextId - 1, "clauses", len(B))


main()
