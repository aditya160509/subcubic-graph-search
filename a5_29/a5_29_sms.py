import sys
import os
import time
import subprocess
import networkx as nx

if not __debug__:
    raise SystemExit("Enable assertions")

SMS_DIR = os.environ.get("SMS_DIR", "/home/claude/tools/sms")
HERE = os.path.dirname(os.path.abspath(__file__))
WORK = os.environ.get("A5_WORK", "/tmp/a5_29_work")
GENG = os.environ.get("GENG", "nauty-geng")
LABELG = os.environ.get("LABELG", "nauty-labelg")
LOG = []


def say(text):
    LOG.append(text)
    print(text, flush=True)


def parse_edges(line):
    edges = []
    body = line.strip()
    body = body[1:-1]
    parts = body.split("),(")
    for p in parts:
        p = p.replace("(", "").replace(")", "")
        if p == "":
            continue
        a, b = p.split(",")
        edges.append((int(a), int(b)))
    return edges


def dyadic_cycle(G):
    n = G.number_of_nodes()
    if n < 4:
        return 0
    bound = 4
    while bound * 2 <= n:
        bound = bound * 2
    for c in nx.simple_cycles(G, length_bound=bound):
        L = len(c)
        if L >= 4 and (L & (L - 1)) == 0:
            return L
    return 0


def low_count(G):
    total = 0
    for v in G.nodes():
        if G.degree(v) == 2:
            total = total + 1
    return total


def hub_count(G):
    total = 0
    for v in G.nodes():
        if G.degree(v) >= 4:
            total = total + 1
    return total


def canon_many(texts):
    if len(texts) == 0:
        return []
    data = "\n".join(texts) + "\n"
    out = subprocess.run([LABELG, "-q"], input=data, capture_output=True, text=True)
    lines = out.stdout.strip().split("\n")
    assert len(lines) == len(texts)
    return lines


def g6(G):
    return nx.to_graph6_bytes(G, header=False).decode().strip()


def make_cnf(n, mode, b):
    os.makedirs(WORK, exist_ok=True)
    path = WORK + "/" + mode + str(b) + "_n" + str(n) + ".cnf"
    cmd = [sys.executable, HERE + "/a5_29_encode.py", str(n), mode, str(b), path]
    out = subprocess.run(cmd, capture_output=True, text=True)
    assert out.returncode == 0, out.stderr
    return path


def run_sms(n, mode, b, extra):
    cnf = make_cnf(n, mode, b)
    cmd = [SMS_DIR + "/build/src/smsg", "--vertices", str(n), "--all-graphs", "--dyadic-free", "--connected", "--dimacs", cnf]
    for x in extra:
        cmd.append(x)
    t0 = time.time()
    out = subprocess.run(cmd, capture_output=True, text=True)
    dt = time.time() - t0
    graphs = []
    done = False
    for line in out.stdout.splitlines():
        if line.startswith("[("):
            graphs.append(parse_edges(line))
        if line.startswith("Number of graphs:") or line.startswith("All cubes processed"):
            done = True
    assert done, out.stdout[-2000:] + out.stderr[-2000:]
    return graphs, dt


def verify(n, mode, b, edges):
    G = nx.Graph()
    G.add_nodes_from(range(n))
    G.add_edges_from(edges)
    assert nx.is_connected(G)
    assert dyadic_cycle(G) == 0
    assert min(dict(G.degree()).values()) >= 2
    if mode == "sub":
        assert max(dict(G.degree()).values()) <= 3
        assert low_count(G) == b
    else:
        assert low_count(G) <= 3
        assert hub_count(G) >= 1
    return G


def sms_class(n, mode, b, extra):
    graphs, dt = run_sms(n, mode, b, extra)
    texts = []
    for edges in graphs:
        G = verify(n, mode, b, edges)
        texts.append(g6(G))
    keys = canon_many(texts)
    found = {}
    for k in keys:
        found[k] = 1
    return found, dt, len(graphs)


def geng_class(n, mode, b):
    if mode == "sub":
        assert (3 * n - b) % 2 == 0
        e = (3 * n - b) // 2
        cmd = [GENG, "-c", "-f", "-q", "-d2", "-D3", str(n), str(e) + ":" + str(e)]
    else:
        cmd = [GENG, "-c", "-f", "-q", "-d2", str(n), str((3 * n - 3 + 1) // 2) + ":0"]
    out = subprocess.run(cmd, capture_output=True, text=True)
    texts = []
    for line in out.stdout.split():
        G = nx.from_graph6_bytes(line.encode())
        if mode == "sub":
            if low_count(G) != b:
                continue
        else:
            if low_count(G) > 3 or hub_count(G) == 0:
                continue
        if dyadic_cycle(G) != 0:
            continue
        texts.append(g6(G))
    keys = canon_many(texts)
    found = {}
    for k in keys:
        found[k] = 1
    return found


def selftest():
    assert dyadic_cycle(nx.complete_graph(4)) == 4
    assert dyadic_cycle(nx.cycle_graph(5)) == 0
    assert dyadic_cycle(nx.petersen_graph()) == 8
    f7, dt, raw = sms_class(7, "sub", 3, [])
    assert len(f7) == 2
    f15, dt, raw = sms_class(15, "sub", 3, [])
    assert len(f15) == 1
    for k in f7:
        say("X7 " + k)
    for k in f15:
        say("X15 " + k)
    checks = 0
    for n in range(4, 15):
        for b in range(0, 4):
            if (3 * n - b) % 2 != 0:
                continue
            a, dt, raw = sms_class(n, "sub", b, [])
            g = geng_class(n, "sub", b)
            assert a == g, (n, b, len(a), len(g))
            checks = checks + 1
            if len(a) > 0:
                say("cross-check sub n=" + str(n) + " b=" + str(b) + " count=" + str(len(a)))
    for n in range(8, 16):
        for b in range(4, 7):
            if (3 * n - b) % 2 != 0:
                continue
            a, dt, raw = sms_class(n, "sub", b, [])
            g = geng_class(n, "sub", b)
            assert a == g, (n, b, len(a), len(g))
            checks = checks + 1
            say("cross-check sub n=" + str(n) + " b=" + str(b) + " count=" + str(len(a)))
    for n in range(4, 13):
        a, dt, raw = sms_class(n, "hub", 3, [])
        g = geng_class(n, "hub", 3)
        assert a == g, (n, len(a), len(g))
        checks = checks + 1
        say("cross-check hub n=" + str(n) + " count=" + str(len(a)))
    say("selftest OK: X7a, X7b, X15 reproduced; SMS = geng on " + str(checks) + " (order, class) cells")


def main():
    args = sys.argv[1:]
    if args[0] == "selftest":
        selftest()
        return
    n = int(args[0])
    mode = args[1]
    b = int(args[2])
    extra = args[3:]
    found, dt, raw = sms_class(n, mode, b, extra)
    say("n=" + str(n) + " mode=" + mode + " b=" + str(b) + " extra=" + " ".join(extra) + " raw=" + str(raw) + " noniso=" + str(len(found)) + " time=" + str(round(dt, 1)) + "s COMPLETE")
    for k in found:
        say("HIT " + k)


main()
