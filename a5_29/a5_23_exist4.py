import sys
import os
import time
import itertools
import subprocess
import networkx as nx

if not __debug__:
    raise SystemExit("Enable assertions")

HERE = os.path.dirname(os.path.abspath(__file__))
SMS2 = os.environ.get("SMS2_DIR", "/home/claude/tools/sms2")
WORK = os.environ.get("A5_WORK", "/tmp/a5_23_work")
LABELG = os.environ.get("LABELG", "nauty-labelg")
LOG = []


def say(text):
    LOG.append(text)
    print(text, flush=True)


def components(n, adj, removed):
    comp = [-1] * n
    c = 0
    for s in range(n):
        if comp[s] >= 0:
            continue
        comp[s] = c
        stack = [s]
        while len(stack) > 0:
            v = stack.pop()
            for w in adj[v]:
                key = (min(v, w), max(v, w))
                if key in removed:
                    continue
                if comp[w] < 0:
                    comp[w] = c
                    stack.append(w)
        c = c + 1
    return comp, c


def bad_cut(G, maxcut):
    n = G.number_of_nodes()
    adj = []
    for v in range(n):
        adj.append(list(G.neighbors(v)))
    ports = set()
    for v in range(n):
        if G.degree(v) == 2:
            ports.add(v)
    edges = []
    for u, v in G.edges():
        edges.append((min(u, v), max(u, v)))
    for size in range(1, maxcut + 1):
        for F in itertools.combinations(edges, size):
            removed = set(F)
            comp, c = components(n, adj, removed)
            if c < 2:
                continue
            for r in range(1, c):
                for part in itertools.combinations(range(c), r):
                    inside = set(part)
                    X = set()
                    for v in range(n):
                        if comp[v] in inside:
                            X.add(v)
                    cut = 0
                    ex = 0
                    ey = 0
                    for (u, v) in edges:
                        a = u in X
                        b = v in X
                        if a and b:
                            ex = ex + 1
                        elif (not a) and (not b):
                            ey = ey + 1
                        else:
                            cut = cut + 1
                    if cut > maxcut:
                        continue
                    if len(X & ports) > 0:
                        continue
                    if ex < len(X):
                        continue
                    ylen = n - len(X)
                    yports = len(ports) - len(X & ports)
                    if yports == 0 and ey < ylen:
                        continue
                    return (cut, sorted(X))
    return None


def dyadic_lengths(G, bound):
    found = set()
    for c in nx.simple_cycles(G, length_bound=bound):
        L = len(c)
        if L >= 4 and (L & (L - 1)) == 0:
            found.add(L)
    return found


def parse_edges(line):
    edges = []
    body = line.strip()[1:-1]
    for p in body.split("),("):
        p = p.replace("(", "").replace(")", "")
        if p == "":
            continue
        a, b = p.split(",")
        edges.append((int(a), int(b)))
    return edges


def sms_graphs(n, mode, b, maxlen, allgraphs, timeout):
    os.makedirs(WORK, exist_ok=True)
    cnf = WORK + "/" + mode + str(b) + "_n" + str(n) + ".cnf"
    out = subprocess.run([sys.executable, HERE + "/a5_29_encode.py", str(n), mode, str(b), cnf], capture_output=True, text=True)
    assert out.returncode == 0, out.stderr
    cmd = [SMS2 + "/build/src/smsg", "--vertices", str(n), "--dyadic-free", "--dyadic-max", str(maxlen), "--connected", "--dimacs", cnf]
    if allgraphs:
        cmd.append("--all-graphs")
    try:
        res = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        text = res.stdout
        done = True
    except subprocess.TimeoutExpired as e:
        text = ""
        if e.stdout is not None:
            if isinstance(e.stdout, bytes):
                text = e.stdout.decode()
            else:
                text = e.stdout
        done = False
    graphs = []
    for line in text.splitlines():
        if line.startswith("[("):
            G = nx.Graph()
            G.add_nodes_from(range(n))
            G.add_edges_from(parse_edges(line))
            graphs.append(G)
    return graphs, done


def g6(G):
    return nx.to_graph6_bytes(G, header=False).decode().strip()


def selftest():
    P = nx.petersen_graph()
    assert bad_cut(P, 4) is None
    prism = nx.circular_ladder_graph(3)
    r = bad_cut(prism, 4)
    assert r is not None and r[0] == 3
    r = bad_cut(nx.circular_ladder_graph(6), 4)
    assert r is not None and r[0] == 4
    D = nx.dodecahedral_graph()
    assert bad_cut(D, 4) is None
    H = nx.cycle_graph(5)
    H.add_edge(0, 2)
    assert bad_cut(H, 4) is None
    say("selftest OK (Petersen and dodecahedron cyclically 5-edge-connected; C3xK2 has a cyclic 3-cut, C6xK2 a cyclic 4-cut)")


def main():
    args = sys.argv[1:]
    if args[0] == "selftest":
        selftest()
        return
    if args[0] == "enum":
        n = int(args[1])
        b = int(args[2])
        maxlen = int(args[3])
        t0 = time.time()
        graphs, done = sms_graphs(n, "sub", b, maxlen, True, 36000)
        good = 0
        seen = {}
        hist = {}
        for G in graphs:
            key = g6(G)
            r = bad_cut(G, 4)
            if r is None:
                good = good + 1
                seen[key] = 1
            else:
                hist[r[0]] = hist.get(r[0], 0) + 1
        canon = subprocess.run([LABELG, "-q"], input="\n".join(list(seen.keys())) + "\n", capture_output=True, text=True).stdout.split()
        uniq = {}
        for k in canon:
            uniq[k] = 1
        say("enum n=" + str(n) + " deficit=" + str(b) + " forbid<=" + str(maxlen) + " graphs(raw)=" + str(len(graphs)) + " port-cyc5ec(raw)=" + str(good) + " noniso=" + str(len(uniq)) + " complete=" + str(done) + " time=" + str(round(time.time() - t0, 1)) + "s")
        say("  smallest port-free cyclic cut sizes among the rest: " + str(sorted(hist.items())))
        for k in uniq:
            say("PC5 " + k)
        return
    if args[0] == "find":
        n = int(args[1])
        mode = args[2]
        b = int(args[3])
        maxlen = int(args[4])
        timeout = int(args[5])
        t0 = time.time()
        graphs, done = sms_graphs(n, mode, b, maxlen, False, timeout)
        if len(graphs) == 0:
            say("find n=" + str(n) + " " + mode + " b=" + str(b) + " forbid<=" + str(maxlen) + " none found complete=" + str(done) + " time=" + str(round(time.time() - t0, 1)) + "s")
            return
        G = graphs[0]
        r = bad_cut(G, 4)
        lens = dyadic_lengths(G, 64)
        say("find n=" + str(n) + " " + mode + " b=" + str(b) + " forbid<=" + str(maxlen) + " graph=" + g6(G) + " dyadic lengths present=" + str(sorted(lens)) + " smallest bad cut=" + str(r) + " time=" + str(round(time.time() - t0, 1)) + "s")
        return


if __name__ == "__main__":
    main()
