// C11-1 adversary for PS: make (WS) and the exact SD5 sweep computable on concrete hosts.
// Skeleton host = simple cubic graph; each skeleton vertex carries a C105 fibre window [lo,hi]
// (plain 0..0, triangle 1..2, X7b 2..6, X15 5..14; common windows of C105.5).
// For a source cycle C, a receiver edge xy off C with designated arm ports, a min-cost seed
// linkage and a radius a, this builds the SD5 shortest-path forest, colours, arms, retained
// positions, the weighted gap B, the tight arm cap A, and then:
//   (1) literal (WS) with a search over (X0,Y);
//   (2) exact SD5 sweep: one physical interval per opposite-coloured oriented arc, fine bank =
//       interior arc fibres only (canonical turns elsewhere);
//   (3) exact full C105.6 interval on the same cycles (every traversed fibre switchable).
// Every claimed hit is rebuilt as an explicit skeleton cycle and checked (simple, adjacent,
// length bookkeeping).  Ground truth: bounded DFS for any skeleton cycle whose C105 interval
// contains a power of two.
// Build: g++ -O2 -march=native -o ws_mech ws_mech.cpp
// Run:   ./ws_mech selftest
//        ./ws_mech batch <family> <nhosts> <seed> <part> <nparts> [family params]
#include <bits/stdc++.h>
using namespace std;

typedef long long ll;

struct Host {
    string name;
    int n = 0;
    vector<vector<int>> adj;
    vector<int> lo, hi;
    vector<int> fixedCycle;   // optional prescribed source cycle
    int fx = -1, fy = -1, fxd = -1, fyd = -1; // optional prescribed receivers
};

static void addEdge(Host &H, int a, int b) {
    H.adj[a].push_back(b);
    H.adj[b].push_back(a);
}

static void initHost(Host &H, int n) {
    H.n = n;
    H.adj.assign(n, vector<int>());
    H.lo.assign(n, 0);
    H.hi.assign(n, 0);
}

static bool isSimpleCubic(const Host &H) {
    for (int v = 0; v < H.n; v++) {
        if ((int)H.adj[v].size() != 3) return false;
        for (int i = 0; i < 3; i++) {
            if (H.adj[v][i] == v) return false;
            for (int j = i + 1; j < 3; j++) if (H.adj[v][i] == H.adj[v][j]) return false;
        }
    }
    return true;
}

static bool hasEdge(const Host &H, int a, int b) {
    for (int i = 0; i < (int)H.adj[a].size(); i++) if (H.adj[a][i] == b) return true;
    return false;
}

static bool connectedAll(const Host &H) {
    vector<int> seen(H.n, 0);
    vector<int> st;
    st.push_back(0);
    seen[0] = 1;
    int c = 1;
    while (!st.empty()) {
        int v = st.back();
        st.pop_back();
        for (int i = 0; i < (int)H.adj[v].size(); i++) {
            int u = H.adj[v][i];
            if (!seen[u]) { seen[u] = 1; c++; st.push_back(u); }
        }
    }
    return c == H.n;
}

static int girth(const Host &H) {
    int best = INT_MAX;
    vector<int> dist(H.n), par(H.n);
    for (int s = 0; s < H.n; s++) {
        fill(dist.begin(), dist.end(), -1);
        dist[s] = 0;
        par[s] = -1;
        deque<int> q;
        q.push_back(s);
        while (!q.empty()) {
            int v = q.front();
            q.pop_front();
            if (2 * dist[v] + 1 >= best) break;
            for (int i = 0; i < 3; i++) {
                int u = H.adj[v][i];
                if (dist[u] < 0) { dist[u] = dist[v] + 1; par[u] = v; q.push_back(u); }
                else if (par[v] != u) {
                    int len = dist[u] + dist[v] + 1;
                    if (len < best) best = len;
                }
            }
        }
    }
    return best;
}

// cyclic 4-edge-connectivity of a cubic graph: no cut of size <=2, no nontrivial 3-cut
static int tin[200000], low_[200000], timer_;
static vector<pair<int,int>> bridgesFound;
static void bridgeDfs(const Host &H, int v, int pe, int banA, int banB, vector<vector<int>> &eid) {
    // iterative to be safe on big hosts
    vector<array<int,3>> st;
    st.push_back({v, pe, 0});
    tin[v] = low_[v] = ++timer_;
    while (!st.empty()) {
        array<int,3> &top = st.back();
        int x = top[0], pex = top[1];
        if (top[2] < 3) {
            int i = top[2]++;
            int u = H.adj[x][i];
            int e = eid[x][i];
            if (e == pex || e == banA || e == banB) continue;
            if (tin[u]) { low_[x] = min(low_[x], tin[u]); }
            else {
                tin[u] = low_[u] = ++timer_;
                st.push_back({u, e, 0});
            }
        } else {
            st.pop_back();
            if (!st.empty()) {
                int p = st.back()[0];
                low_[p] = min(low_[p], low_[x]);
                if (low_[x] > tin[p]) bridgesFound.push_back({p, x});
            }
        }
    }
}

static int componentSizeAvoiding(const Host &H, int start, vector<vector<int>> &eid, int ba, int bb, int bc) {
    vector<char> seen(H.n, 0);
    vector<int> st;
    st.push_back(start);
    seen[start] = 1;
    int c = 1;
    while (!st.empty()) {
        int v = st.back();
        st.pop_back();
        for (int i = 0; i < 3; i++) {
            int e = eid[v][i];
            if (e == ba || e == bb || e == bc) continue;
            int u = H.adj[v][i];
            if (!seen[u]) { seen[u] = 1; c++; st.push_back(u); }
        }
    }
    return c;
}

static bool cyclic4ec(const Host &H) {
    if (!connectedAll(H)) return false;
    vector<vector<int>> eid(H.n, vector<int>(3, -1));
    vector<pair<int,int>> edges;
    for (int v = 0; v < H.n; v++)
        for (int i = 0; i < 3; i++) {
            int u = H.adj[v][i];
            if (v < u) {
                int id = edges.size();
                edges.push_back({v, u});
                eid[v][i] = id;
                for (int j = 0; j < 3; j++) if (H.adj[u][j] == v) eid[u][j] = id;
            }
        }
    int m = edges.size();
    for (int a = 0; a < m; a++)
        for (int b = a + 1; b < m; b++) {
            for (int v = 0; v < H.n; v++) tin[v] = 0;
            timer_ = 0;
            bridgesFound.clear();
            bridgeDfs(H, 0, -1, a, b, eid);
            for (int v = 0; v < H.n; v++) if (!tin[v]) return false; // 2-edge cut
            for (int k = 0; k < (int)bridgesFound.size(); k++) {
                int p = bridgesFound[k].first, x = bridgesFound[k].second;
                int g = -1;
                for (int j = 0; j < 3; j++) if (H.adj[p][j] == x) g = eid[p][j];
                if (g == a || g == b) continue;
                int s = componentSizeAvoiding(H, x, eid, a, b, g);
                if (s >= 2 && H.n - s >= 2) return false;
            }
        }
    return true;
}

// ---------------------------------------------------------------- min cost flow
struct MCF {
    struct E { int to, cap, cost; };
    vector<E> es;
    vector<vector<int>> g;
    void init(int N) { es.clear(); g.assign(N, vector<int>()); }
    int add(int a, int b, int cap, int cost) {
        g[a].push_back(es.size()); es.push_back({b, cap, cost});
        g[b].push_back(es.size()); es.push_back({a, 0, -cost});
        return es.size() - 2;
    }
    // returns flow achieved (<= want)
    int run(int s, int t, int want) {
        int N = g.size();
        int flow = 0;
        vector<int> dist(N), inq(N), pe(N);
        while (flow < want) {
            fill(dist.begin(), dist.end(), INT_MAX);
            fill(pe.begin(), pe.end(), -1);
            dist[s] = 0;
            deque<int> q;
            q.push_back(s);
            inq.assign(N, 0);
            inq[s] = 1;
            while (!q.empty()) {
                int v = q.front();
                q.pop_front();
                inq[v] = 0;
                for (int k = 0; k < (int)g[v].size(); k++) {
                    int id = g[v][k];
                    if (es[id].cap > 0 && dist[v] + es[id].cost < dist[es[id].to]) {
                        dist[es[id].to] = dist[v] + es[id].cost;
                        pe[es[id].to] = id;
                        if (!inq[es[id].to]) { inq[es[id].to] = 1; q.push_back(es[id].to); }
                    }
                }
            }
            if (dist[t] == INT_MAX) break;
            int v = t;
            while (v != s) {
                int id = pe[v];
                es[id].cap -= 1;
                es[id ^ 1].cap += 1;
                v = es[id ^ 1].to;
            }
            flow++;
        }
        return flow;
    }
};

// ---------------------------------------------------------------- results
struct Stats {
    ll configs = 0;
    ll seedsFound = 0;
    bool wsLiteral = false;
    bool wsRobust = false;      // the realised range itself doubles: power guaranteed for any alignment
    string robustWitness;
    bool sd5Exact = false;
    bool fullExact = false;
    bool sd5FineHit = false;
    ll coarseOnlyHits = 0, fineHits = 0;
    int bestDeficit = INT_MAX;      // min over configs of G - (Wmax+4)
    int minG = INT_MAX;
    int maxDec = 0;
    int bestB = INT_MAX, bestA = INT_MAX;
    ll sd5Power = -1, fullPower = -1, wsPower = -1;
    string wsWitness, sd5Witness;
};

static bool powerIn(ll a, ll b, ll &P) {
    if (b < 4) return false;
    if (a < 4) a = 4;
    ll p = 1;
    while (p < a) p <<= 1;
    if (p <= b) { P = p; return true; }
    return false;
}

static ll nextpow2(ll v) {
    ll p = 1;
    while (p < v) p <<= 1;
    return p;
}

// ---------------------------------------------------------------- one configuration
struct Config {
    vector<int> C;      // source cycle, oriented
    int x, y, xd, yd;
};

static vector<int> onCidx;   // index on C or -1
static vector<char> reservedV;   // outside path and its pockets (outside-bank mode)
struct Adj { vector<int> shortArc, longArc; int delta; };
static vector<int> obVerts;      // outside path baseline, x ... y
static vector<Adj> obAdj;        // threaded near-antipodal pockets on it
static int obW = -1;             // sum of deltas (fine width on O), -1 = mode off
static bool obStep2 = false;     // bipartite host: all pockets delta 2, all cycles even

// Evaluate one (C,x,y,xd,yd) with several seeds and radii.
static void evalConfig(const Host &H, const Config &cf, const vector<int> &avals, int nSeeds,
                       mt19937_64 &rng, Stats &st, bool verbose) {
    int n = H.n;
    const vector<int> &C = cf.C;
    int len = C.size();
    int x = cf.x, y = cf.y, xd = cf.xd, yd = cf.yd;
    for (int k = 0; k < len; k++) onCidx[C[k]] = k;
    auto cleanup = [&]() { for (int k = 0; k < len; k++) onCidx[C[k]] = -1; };
    if (onCidx[x] >= 0 || onCidx[y] >= 0 || xd == yd || (obW < 0 && !hasEdge(H, x, y)) || !hasEdge(H, x, xd) || !hasEdge(H, y, yd)
        || xd == y || yd == x) { cleanup(); return; }
    // third neighbour of each C vertex
    vector<int> third(len, -1);
    for (int k = 0; k < len; k++) {
        int v = C[k], pv = C[(k + len - 1) % len], nv = C[(k + 1) % len];
        for (int i = 0; i < 3; i++) {
            int u = H.adj[v][i];
            if (u != pv && u != nv) third[k] = u;
        }
        if (third[k] < 0) { cleanup(); return; }
    }
    auto inF = [&](int v) { return onCidx[v] < 0 && v != x && v != y && !(reservedV.size() && reservedV[v]); };
    // H adjacency (arm region with pendants)
    vector<vector<int>> A(n);
    vector<char> isPos(n, 0);
    for (int v = 0; v < n; v++) if (inF(v))
        for (int i = 0; i < 3; i++) { int u = H.adj[v][i]; if (inF(u)) A[v].push_back(u); }
    for (int k = 0; k < len; k++) {
        int c = C[k], t = third[k];
        if (inF(t)) { A[c].push_back(t); A[t].push_back(c); isPos[c] = 1; }
        else if (t == x && xd == c) { A[c].push_back(x); A[x].push_back(c); isPos[c] = 1; }
        else if (t == y && yd == c) { A[c].push_back(y); A[y].push_back(c); isPos[c] = 1; }
    }
    if (inF(xd)) { A[x].push_back(xd); A[xd].push_back(x); }
    else if (onCidx[xd] < 0) { cleanup(); return; }
    if (inF(yd)) { A[y].push_back(yd); A[yd].push_back(y); }
    else if (onCidx[yd] < 0) { cleanup(); return; }
    int npos = 0;
    for (int k = 0; k < len; k++) if (isPos[C[k]]) npos++;
    if (npos < 2) { cleanup(); return; }
    // weighted prefix along C
    vector<ll> wp(len + 1, 0);
    for (int k = 0; k < len; k++) wp[k + 1] = wp[k] + 1 + H.lo[C[k]];
    ll LC = wp[len];
    int e = 0;
    for (int k = 0; k < len; k++) e = max(e, H.hi[C[k]]);
    e = max(e, max(H.hi[x], H.hi[y]));
    vector<int> decPref(len + 1, 0), loPref(len + 1, 0), widPref(len + 1, 0);
    for (int k = 0; k < len; k++) {
        decPref[k + 1] = decPref[k] + (H.hi[C[k]] > H.lo[C[k]] ? 1 : 0);
        loPref[k + 1] = loPref[k] + H.lo[C[k]];
        widPref[k + 1] = widPref[k] + (H.hi[C[k]] - H.lo[C[k]]);
    }
    // interior sums on forward arc i->j (exclusive)
    auto arcInt = [&](int i, int j, const vector<int> &pref) -> ll {
        if (j > i) return pref[j] - pref[i + 1];
        return (pref[len] - pref[i + 1]) + pref[j];
    };
    auto arcW = [&](int i, int j) -> ll { // weighted forward distance
        if (j > i) return wp[j] - wp[i];
        return LC - wp[i] + wp[j];
    };
    st.configs++;
    for (int sd = 0; sd < nSeeds; sd++) {
        // flow network
        MCF f;
        int S = 2 * n, T = 2 * n + 1;
        f.init(2 * n + 2);
        vector<int> pen(n, 0);
        if (sd > 0) for (int v = 0; v < n; v++) pen[v] = (int)(rng() % 3);
        vector<int> inOut(n, -1);
        for (int v = 0; v < n; v++) if (!A[v].empty() && (inF(v) || isPos[v] || v == x || v == y))
            inOut[v] = f.add(2 * v, 2 * v + 1, 1, pen[v]);
        for (int v = 0; v < n; v++) if (inOut[v] >= 0)
            for (int i = 0; i < (int)A[v].size(); i++) {
                int u = A[v][i];
                if (inOut[u] >= 0) f.add(2 * v + 1, 2 * u, 1, 1);
            }
        for (int k = 0; k < len; k++) if (isPos[C[k]]) f.add(S, 2 * C[k], 1, 0);
        f.add(2 * x + 1, T, 1, 0);
        f.add(2 * y + 1, T, 1, 0);
        int fl = f.run(S, T, 2);
        if (fl < 2) { if (getenv("WS_DEBUG")) fprintf(stderr, "no seed: len=%d npos=%d flow=%d x=%d y=%d xd=%d yd=%d inFxd=%d inFyd=%d\n", len, npos, fl, x, y, xd, yd, (int)inF(xd), (int)inF(yd)); cleanup(); return; }
        st.seedsFound++;
        // extract paths: from each position with used S edge
        vector<vector<int>> paths;
        {
            // used arcs v_out->u_in with flow: original cap 1, now cap 0 and cost 1
            vector<int> nxt(n, -1);
            for (int v = 0; v < n; v++) if (inOut[v] >= 0)
                for (int k = 0; k < (int)f.g[2 * v + 1].size(); k++) {
                    int id = f.g[2 * v + 1][k];
                    if ((id & 1) == 0 && f.es[id].cap == 0 && f.es[id].to < 2 * n && f.es[id].to % 2 == 0)
                        nxt[v] = f.es[id].to / 2;
                }
            for (int k = 0; k < (int)f.g[S].size(); k++) {
                int id = f.g[S][k];
                if ((id & 1) == 0 && f.es[id].cap == 0) {
                    int v = f.es[id].to / 2;
                    vector<int> p;
                    p.push_back(v);
                    int guard = 0;
                    while (v != x && v != y) {
                        v = nxt[v];
                        assert(v >= 0);
                        p.push_back(v);
                        assert(++guard <= n);
                    }
                    paths.push_back(p);
                }
            }
        }
        assert(paths.size() == 2);
        if (paths[0].back() != x) swap(paths[0], paths[1]);
        assert(paths[0].back() == x && paths[1].back() == y);
        {
            set<int> used;
            for (int q = 0; q < 2; q++) for (int i = 0; i < (int)paths[q].size(); i++) {
                assert(!used.count(paths[q][i]));
                used.insert(paths[q][i]);
                if (i) { assert(hasEdge(H, paths[q][i - 1], paths[q][i])); }
            }
            assert(onCidx[paths[0][0]] >= 0 && onCidx[paths[1][0]] >= 0);
        }
        int Sk = (int)paths[0].size() - 1 + (int)paths[1].size() - 1;
        // BFS forest from seed vertices
        vector<int> dist(n, -1), root(n, -1), par(n, -1), colour(n, -1), tail(n, 0);
        deque<int> q;
        for (int c = 0; c < 2; c++)
            for (int i = 0; i < (int)paths[c].size(); i++) {
                int v = paths[c][i];
                dist[v] = 0; root[v] = v; colour[v] = c; tail[v] = (int)paths[c].size() - 1 - i;
                q.push_back(v);
            }
        while (!q.empty()) {
            int v = q.front(); q.pop_front();
            if (isPos[v] && dist[v] > 0) continue;     // pendant leaf
            if ((v == x || v == y)) continue;          // receiver pendants
            for (int i = 0; i < (int)A[v].size(); i++) {
                int u = A[v][i];
                if (dist[u] < 0) {
                    dist[u] = dist[v] + 1; root[u] = root[v]; colour[u] = colour[v]; par[u] = v;
                    q.push_back(u);
                }
            }
        }
        // arms for positions
        vector<int> armLen(len, -1), armLo(len, 0), armHi(len, 0);
        auto buildArm = [&](int k) {
            vector<int> arm;
            int c = C[k];
            int v = c;
            arm.push_back(v);
            while (par[v] >= 0) { v = par[v]; arm.push_back(v); }
            int r = v;
            int col = colour[r];
            const vector<int> &P = paths[col];
            int at = -1;
            for (int i = 0; i < (int)P.size(); i++) if (P[i] == r) at = i;
            assert(at >= 0);
            for (int i = at + 1; i < (int)P.size(); i++) arm.push_back(P[i]);
            return arm;
        };
        for (int k = 0; k < len; k++) {
            int c = C[k];
            if (!isPos[c] || dist[c] < 0) continue;
            vector<int> arm = buildArm(k);
            armLen[k] = (int)arm.size() - 1;
            assert(armLen[k] == dist[c] + tail[root[c]]);
            for (int i = 1; i + 1 < (int)arm.size(); i++) { armLo[k] += H.lo[arm[i]]; armHi[k] += H.hi[arm[i]]; }
        }
        for (int ai = 0; ai < (int)avals.size(); ai++) {
            int a = avals[ai];
            vector<int> ret;
            for (int k = 0; k < len; k++) {
                int c = C[k];
                if (!isPos[c] || dist[c] < 0) continue;
                if (dist[c] <= a) ret.push_back(k);
            }
            int c0 = 0, c1 = 0;
            for (int i = 0; i < (int)ret.size(); i++) { if (colour[C[ret[i]]] == 0) c0++; else c1++; }
            if (c0 == 0 || c1 == 0) continue;
            int r = ret.size();
            ll B = 0;
            for (int i = 0; i < r; i++) {
                int a1 = ret[i], a2 = ret[(i + 1) % r];
                ll g = (r == 1) ? LC : arcW(a1, a2);
                if (i == r - 1) g = LC - wp[a1] + wp[ret[0]];
                B = max(B, g);
            }
            ll mx0 = 0, mx1 = 0;
            for (int i = 0; i < r; i++) {
                int k = ret[i];
                ll ph = armLen[k] + armLo[k];
                if (colour[C[k]] == 0) mx0 = max(mx0, ph); else mx1 = max(mx1, ph);
            }
            ll Atight = mx0 + mx1;
            int R = 3;
            ll Bout = 1 + H.lo[x] + H.lo[y];
            ll G = 2 * B + Atight + 3 * e + R + 1;
            // pairs
            struct PR { ll w; int dec; int i, j; };
            vector<PR> prs;
            prs.reserve((size_t)r * r);
            int maxDec = 0;
            for (int ii = 0; ii < r; ii++) for (int jj = 0; jj < r; jj++) {
                if (ii == jj) continue;
                int i = ret[ii], j = ret[jj];
                if (colour[C[i]] == colour[C[j]]) continue;
                ll w = arcW(i, j);
                int dec = (int)arcInt(i, j, decPref);
                prs.push_back({w, dec, i, j});
                maxDec = max(maxDec, dec);
                // exact cycle interval
                ll arcEdges = (j > i) ? (j - i) : (len - i + j);
                ll ell = armLen[i] + arcEdges + armLen[j] + 1;
                ll base = ell + armLo[i] + armLo[j] + H.lo[C[i]] + H.lo[C[j]] + arcInt(i, j, loPref) + H.lo[x] + H.lo[y];
                ll fine = arcInt(i, j, widPref);
                ll full = fine + (armHi[i] - armLo[i]) + (armHi[j] - armLo[j]) + (H.hi[C[i]] - H.lo[C[i]])
                          + (H.hi[C[j]] - H.lo[C[j]]) + (H.hi[x] - H.lo[x]) + (H.hi[y] - H.lo[y]);
                ll P;
                if (obW >= 0) continue;
                bool hitS = powerIn(base, base + fine, P);
                if (hitS) { if (P > base) { st.fineHits++; st.sd5FineHit = true; } else st.coarseOnlyHits++; }
                ll P2;
                bool hitF = powerIn(base, base + full, P2);
                if (hitS || hitF) {
                    // rebuild and verify the explicit skeleton cycle once per success kind
                    if ((hitS && !st.sd5Exact) || (hitF && !st.fullExact)) {
                        vector<int> armI = buildArm(i), armJ = buildArm(j);
                        vector<int> cyc;
                        for (int t = (int)armI.size() - 1; t >= 1; t--) cyc.push_back(armI[t]);
                        int k = i;
                        while (true) { cyc.push_back(C[k]); if (k == j) break; k = (k + 1) % len; }
                        for (int t = 1; t < (int)armJ.size(); t++) cyc.push_back(armJ[t]);
                        // cyc runs from arm-end (x or y) to the other end; closing edge xy
                        set<int> sv(cyc.begin(), cyc.end());
                        assert(sv.size() == cyc.size());
                        for (int t = 0; t + 1 < (int)cyc.size(); t++) assert(hasEdge(H, cyc[t], cyc[t + 1]));
                        assert((cyc.front() == x && cyc.back() == y) || (cyc.front() == y && cyc.back() == x));
                        assert(hasEdge(H, cyc.front(), cyc.back()));
                        assert((ll)cyc.size() == ell);
                        ll lsum = 0, hsum = 0;
                        for (int t = 0; t < (int)cyc.size(); t++) { lsum += H.lo[cyc[t]]; hsum += H.hi[cyc[t]]; }
                        assert(ell + lsum == base);
                        assert(ell + hsum == base + full);
                        if (hitS && !st.sd5Exact) {
                            st.sd5Exact = true; st.sd5Power = P;
                            char buf[200];
                            snprintf(buf, sizeof buf, "len%d a=%d i=%d j=%d base=%lld fine=%lld P=%lld", len, a, i, j, base, fine, P);
                            st.sd5Witness = buf;
                        }
                        if (hitF && !st.fullExact) { st.fullExact = true; st.fullPower = P2; }
                    }
                }
            }
            st.maxDec = max(st.maxDec, maxDec);
            if (G < st.minG) st.minG = (int)G;
            ll Wmax = maxDec >= 3 ? 4 * ((maxDec - 3) / 4) : -1000000;
            int deficit = (int)(G - (Wmax + 4));
            if (maxDec < 3) deficit = (int)G;   // no reserve possible
            if (deficit < st.bestDeficit) { st.bestDeficit = deficit; st.bestB = (int)B; st.bestA = (int)Atight; }
            if (obW >= 0) {
                ll Bo = (ll)obVerts.size() - 1;
                for (int t = 0; t < (int)obVerts.size(); t++) Bo += H.lo[obVerts[t]];
                ll Gu = 2 * B + Atight + 3 * e;
                if (Gu < st.minG) st.minG = (int)Gu;
                int defu = (int)(Gu - obW);
                if (defu < st.bestDeficit) { st.bestDeficit = defu; st.bestB = (int)B; st.bestA = (int)Atight; }
                bool gapOk = obStep2 ? (obW + 2 >= Gu + 1) : (obW >= Gu);
                if (getenv("WS_TRACE")) fprintf(stderr, "trace len=%d LC=%lld a=%d ret=%d B=%lld A=%lld Gu=%lld W'=%d Bo=%lld needLC=%lld\n", len, LC, a, r, B, Atight, Gu, obW, Bo, Bo + 6 * B + 2 * Atight + 5 * e + 3 - obW);
                if (gapOk && !st.wsRobust) {
                    ll lowEnd = Bo + 1 + 2 * B + Atight + 2 * e;
                    ll highEnd = Bo + (LC - 1) - 2 * B - e + obW;
                    if (LC - 1 - 2 * B >= 1 && 2 * max((ll)4, lowEnd) <= highEnd) {
                        st.wsRobust = true;
                        char buf[200];
                        snprintf(buf, sizeof buf, "ROBUST len%d a=%d B=%lld A=%lld Gu=%lld W'=%d Bout=%lld range=[%lld,%lld]", len, a, B, Atight, Gu, obW, Bo, lowEnd, highEnd);
                        st.robustWitness = buf;
                    }
                }
                if (st.wsLiteral) continue;
                if (!gapOk) continue;
                ll X0 = 1, Y = LC - 1;
                if (Y - 2 * B < X0) continue;
                ll Pt = nextpow2(max((ll)4, Bo + X0 + 2 * B + Atight + 2 * e));
                if (Pt > Bo + Y - 2 * B - e + obW) continue;
                // explicit verification: find an opposite pair whose path plus O can be tuned to Pt
                bool built = false;
                for (int t = 0; t < (int)prs.size() && !built; t++) {
                    int i = prs[t].i, j = prs[t].j;
                    ll arcEdges = (j > i) ? (j - i) : (len - i + j);
                    ll pl = armLen[i] + arcEdges + armLen[j] + armLo[i] + armLo[j] + H.lo[C[i]] + H.lo[C[j]] + arcInt(i, j, loPref);
                    ll d = Pt - pl - Bo;
                    if (d < 0 || d > obW) continue;
                    vector<int> armI = buildArm(i), armJ = buildArm(j);
                    vector<int> cyc;
                    for (int q2 = (int)armI.size() - 1; q2 >= 1; q2--) cyc.push_back(armI[q2]);
                    int k = i;
                    while (true) { cyc.push_back(C[k]); if (k == j) break; k = (k + 1) % len; }
                    for (int q2 = 1; q2 < (int)armJ.size(); q2++) cyc.push_back(armJ[q2]);
                    // choose pockets: twos first, then ones
                    vector<char> useLong(obAdj.size(), 0);
                    ll need = d;
                    for (int q2 = 0; q2 < (int)obAdj.size(); q2++) if (obAdj[q2].delta == 2 && need >= 2) { useLong[q2] = 1; need -= 2; }
                    for (int q2 = 0; q2 < (int)obAdj.size(); q2++) if (obAdj[q2].delta == 1 && need >= 1 && !useLong[q2]) { useLong[q2] = 1; need -= 1; }
                    if (need != 0) continue;
                    // outside path from the far end back: obVerts runs x..y; cyc runs from one end to the other
                    vector<int> ob;
                    int q3 = 0;
                    for (int q2 = 0; q2 < (int)obVerts.size(); q2++) {
                        int v = obVerts[q2];
                        if (q3 < (int)obAdj.size() && v == obAdj[q3].shortArc[0]) {
                            const vector<int> &arc = useLong[q3] ? obAdj[q3].longArc : obAdj[q3].shortArc;
                            for (int z = 0; z < (int)arc.size(); z++) ob.push_back(arc[z]);
                            q2 += (int)obAdj[q3].shortArc.size() - 1;
                            q3++;
                        } else ob.push_back(v);
                    }
                    assert(q3 == (int)obAdj.size());
                    assert(ob.front() == x && ob.back() == y);
                    vector<int> full = cyc;
                    if (cyc.front() == x) { for (int z = (int)ob.size() - 2; z >= 1; z--) full.push_back(ob[z]); }
                    else { for (int z = 1; z + 1 < (int)ob.size(); z++) full.push_back(ob[z]); }
                    set<int> sv(full.begin(), full.end());
                    assert(sv.size() == full.size());
                    for (int z = 0; z < (int)full.size(); z++) assert(hasEdge(H, full[z], full[(z + 1) % full.size()]));
                    ll plen = full.size();
                    for (int z = 0; z < (int)full.size(); z++) plen += H.lo[full[z]];
                    assert(plen == Pt);
                    built = true;
                }
                if (built) {
                    st.wsLiteral = true; st.wsPower = Pt;
                    char buf[240];
                    snprintf(buf, sizeof buf, "OUTSIDE-BANK len%d a=%d B=%lld A=%lld Gu=%lld W'=%d pockets=%d Bout=%lld P=%lld (explicit cycle verified)",
                             len, a, B, Atight, Gu, obW, (int)obAdj.size(), Bo, Pt);
                    st.wsWitness = buf;
                }
                continue;
            }
            if (st.wsLiteral && st.wsRobust) continue;
            if (deficit > 0) continue;
            // literal (WS) search
            sort(prs.begin(), prs.end(), [](const PR &p, const PR &q) { return p.w < q.w; });
            int np = prs.size();
            vector<ll> X0s;
            int grid = 64;
            for (int g = 0; g < grid; g++) X0s.push_back(1 + (LC - 1) * g / grid);
            for (int g = 0; g < (int)X0s.size() && !(st.wsLiteral && st.wsRobust); g++) {
                ll X0 = X0s[g];
                int startIdx = lower_bound(prs.begin(), prs.end(), X0, [](const PR &p, ll v) { return p.w < v; }) - prs.begin();
                int m = INT_MAX;
                for (int t = startIdx; t < np && !(st.wsLiteral && st.wsRobust); t++) {
                    m = min(m, prs[t].dec);
                    ll Y = (t + 1 < np) ? prs[t + 1].w - 1 : LC - 1;
                    if (t + 1 < np && prs[t + 1].w == prs[t].w) continue;
                    if (Y > LC - 1) Y = LC - 1;
                    if (Y < X0 + 2 * B) continue;
                    if (m < 3) break;
                    ll W = 4 * ((m - 3) / 4);
                    if (W + 4 < G) break;
                    ll lowF = max((ll)4, Bout + X0 + 2 * B + Atight + 2 * e + R);
                    if (!st.wsRobust && 2 * lowF <= Bout + Y - 2 * B - e + W) {
                        st.wsRobust = true;
                        char rb[200];
                        snprintf(rb, sizeof rb, "ROBUST fibre len%d a=%d B=%lld A=%lld G=%lld W=%lld X0=%lld Y=%lld", len, a, B, Atight, G, W, X0, Y);
                        st.robustWitness = rb;
                    }
                    ll lhs = nextpow2(max((ll)4, Bout + X0 + 2 * B + Atight + 2 * e + R));
                    ll rhs = Bout + Y - 2 * B - e + W;
                    if (lhs <= rhs && !st.wsLiteral) {
                        st.wsLiteral = true; st.wsPower = lhs;
                        char buf[240];
                        snprintf(buf, sizeof buf, "len%d a=%d seed=%d B=%lld A=%lld e=%d G=%lld W=%lld X0=%lld Y=%lld P=%lld",
                                 len, a, Sk, B, Atight, e, G, W, X0, Y, lhs);
                        st.wsWitness = buf;
                    }
                }
            }
        }
    }
    cleanup();
}

// ---------------------------------------------------------------- source cycles
static vector<vector<int>> sourceCycles(const Host &H, int want, int minLen, mt19937_64 &rng) {
    vector<vector<int>> out;
    set<vector<int>> seenKeys;
    int n = H.n;
    for (int attempt = 0; attempt < 40 && (int)out.size() < want * 4; attempt++) {
        int s = rng() % n;
        vector<int> par(n, -1), depth(n, -1), order;
        vector<array<int,2>> stk;
        depth[s] = 0;
        stk.push_back({s, 0});
        vector<vector<int>> nb(n);
        for (int v = 0; v < n; v++) { nb[v] = H.adj[v]; shuffle(nb[v].begin(), nb[v].end(), rng); }
        vector<pair<int,int>> back;
        while (!stk.empty()) {
            int v = stk.back()[0];
            int &i = stk.back()[1];
            if (i < 3) {
                int u = nb[v][i++];
                if (depth[u] < 0) { depth[u] = depth[v] + 1; par[u] = v; stk.push_back({u, 0}); }
                else if (u != par[v] && depth[u] < depth[v]) back.push_back({v, u});
            } else stk.pop_back();
        }
        for (int k = 0; k < (int)back.size(); k++) {
            int v = back[k].first, u = back[k].second;
            int L = depth[v] - depth[u] + 1;
            if (L < minLen) continue;
            vector<int> cyc;
            int w = v;
            while (w != u) { cyc.push_back(w); w = par[w]; }
            cyc.push_back(u);
            vector<int> key = cyc;
            sort(key.begin(), key.end());
            if (seenKeys.count(key)) continue;
            seenKeys.insert(key);
            out.push_back(cyc);
        }
    }
    // keep a spread: longest ones and some middle
    sort(out.begin(), out.end(), [](const vector<int> &a, const vector<int> &b) { return a.size() > b.size(); });
    vector<vector<int>> pick;
    int m = out.size();
    for (int t = 0; t < want && t < m; t++) {
        int idx = (int)((ll)t * m / max(1, want));
        if (t < want / 2) idx = t;           // half from the longest
        pick.push_back(out[idx]);
    }
    return pick;
}

// ---------------------------------------------------------------- ground truth
static ll gtNodes;
static ll gtCap;
static ll gtPower;
static int gtTarget;
static vector<char> gtVis;
static vector<int> gtDist;
static void gtDfs(const Host &H, int start, int v, int ell, int slo, int shi) {
    if (gtPower > 0 || gtNodes > gtCap) return;
    gtNodes++;
    for (int i = 0; i < 3; i++) {
        int u = H.adj[v][i];
        if (u == start && ell >= 2) {
            int L = ell + 1;
            if (L + slo <= gtTarget && gtTarget <= L + shi) { gtPower = gtTarget; return; }
        } else if (u > start && !gtVis[u]) {
            if (ell + 1 + slo + H.lo[u] + gtDist[u] > gtTarget) continue;
            gtVis[u] = 1;
            gtDfs(H, start, u, ell + 1, slo + H.lo[u], shi + H.hi[u]);
            gtVis[u] = 0;
            if (gtPower > 0) return;
        }
    }
}
static ll groundTruth(const Host &H, int Pmax, ll cap, ll &nodesUsed) {
    gtNodes = 0; gtCap = cap; gtPower = -1;
    gtVis.assign(H.n, 0);
    gtDist.assign(H.n, 0);
    for (int P = 4; P <= Pmax && gtPower < 0; P *= 2) {
        gtTarget = P;
        for (int s = 0; s < H.n && gtPower < 0 && gtNodes <= gtCap; s++) {
            fill(gtDist.begin(), gtDist.end(), INT_MAX / 4);
            gtDist[s] = 0;
            deque<int> q;
            q.push_back(s);
            while (!q.empty()) {
                int v = q.front(); q.pop_front();
                if (gtDist[v] >= P) continue;
                for (int i = 0; i < 3; i++) {
                    int u = H.adj[v][i];
                    if (u >= s && gtDist[u] > gtDist[v] + 1) { gtDist[u] = gtDist[v] + 1; q.push_back(u); }
                }
            }
            gtVis[s] = 1;
            gtDfs(H, s, s, 0, H.lo[s], H.hi[s]);
            gtVis[s] = 0;
        }
    }
    nodesUsed = gtNodes;
    return gtPower;
}

// ---------------------------------------------------------------- families
static void decorate(Host &H, double rho, mt19937_64 &rng, int kind) {
    for (int v = 0; v < H.n; v++) {
        double u = (double)(rng() % 1000000) / 1e6;
        if (u < rho) {
            if (kind == 0) { H.lo[v] = 1; H.hi[v] = 2; }          // triangle
            else if (kind == 1) { H.lo[v] = 2; H.hi[v] = 6; }     // X7b window
            else { if (rng() % 2) { H.lo[v] = 1; H.hi[v] = 2; } else { H.lo[v] = 2; H.hi[v] = 6; } }
        }
    }
}

static bool randomCubic(Host &H, int n, int minGirth, mt19937_64 &rng, int tries) {
    for (int t = 0; t < tries; t++) {
        initHost(H, n);
        vector<int> pts;
        for (int v = 0; v < n; v++) for (int k = 0; k < 3; k++) pts.push_back(v);
        shuffle(pts.begin(), pts.end(), rng);
        bool ok = true;
        for (int i = 0; i < 3 * n; i += 2) {
            int a = pts[i], b = pts[i + 1];
            if (a == b || hasEdge(H, a, b)) { ok = false; break; }
            addEdge(H, a, b);
        }
        if (!ok) continue;
        if (!connectedAll(H)) continue;
        if (girth(H) < minGirth) continue;
        return true;
    }
    return false;
}

static void hexTorus(Host &H, int a, int b) {
    // rows j=0..b-1, positions x=0..2a-1 ; vertex id j*2a+x
    initHost(H, 2 * a * b);
    for (int j = 0; j < b; j++)
        for (int x = 0; x < 2 * a; x++) {
            int v = j * 2 * a + x;
            int r = j * 2 * a + (x + 1) % (2 * a);
            addEdge(H, v, r);
            if (x % 2 == 0) addEdge(H, v, ((j + 1) % b) * 2 * a + x + 1);
        }
}


static void hexComb(Host &H, int a, int b, int j0, int i0, int T, int sp, int h, int tw) {
    hexTorus(H, a, b);
    int W2 = 2 * a;
    auto vid = [&](int j, int x) { return ((j % b + b) % b) * W2 + ((x % W2) + W2) % W2; };
    map<pair<int,int>, int> cnt;
    auto addBrick = [&](int j, int i) {
        int vs[6] = {vid(j, 2 * i), vid(j, 2 * i + 1), vid(j, 2 * i + 2), vid(j + 1, 2 * i + 3), vid(j + 1, 2 * i + 2), vid(j + 1, 2 * i + 1)};
        for (int k = 0; k < 6; k++) {
            int u = vs[k], v = vs[(k + 1) % 6];
            assert(hasEdge(H, u, v));
            cnt[{min(u, v), max(u, v)}]++;
        }
    };
    set<pair<int,int>> bricks;
    for (int i = i0; i < i0 + T * sp; i++) bricks.insert({j0, i});
    for (int t = 0; t < T; t++) for (int r = 1; r <= h; r++) for (int q = 0; q < tw; q++) bricks.insert({j0 + r, i0 + t * sp + q});
    for (int q = 0; q < tw; q++) bricks.insert({j0 - 1, i0 + q});
    for (auto &bk : bricks) addBrick(bk.first, bk.second);
    vector<vector<int>> bad(H.n);
    for (auto &kv : cnt) if (kv.second == 1) { bad[kv.first.first].push_back(kv.first.second); bad[kv.first.second].push_back(kv.first.first); }
    int start = -1;
    for (int v = 0; v < H.n; v++) if (!bad[v].empty()) { assert(bad[v].size() == 2); if (start < 0) start = v; }
    vector<int> cyc;
    int prev = -1, cur = start;
    while (true) {
        cyc.push_back(cur);
        int nx = (bad[cur][0] != prev) ? bad[cur][0] : bad[cur][1];
        prev = cur; cur = nx;
        if (cur == start) break;
        assert((int)cyc.size() <= H.n);
    }
    int tot = 0;
    for (int v = 0; v < H.n; v++) if (!bad[v].empty()) tot++;
    assert(tot == (int)cyc.size());
    H.fixedCycle = cyc;
    H.fx = vid(j0 + h + 3, 2 * (i0 + (T * sp) / 2));
    H.fy = -1;
}

static void binaryRing(Host &H, int k) {
    int m = k / 4;
    // ids: C 0..k-1, D k..k+3, T(j,node) node 1..m-1 -> k+4 + j*(m-1) + node-1
    initHost(H, k + 4 + 4 * (m - 1));
    for (int i = 0; i < k; i++) addEdge(H, i, (i + 1) % k);
    for (int j = 0; j < 4; j++) addEdge(H, k + j, k + (j + 1) % 4);
    auto T = [&](int j, int node) { return k + 4 + j * (m - 1) + node - 1; };
    for (int j = 0; j < 4; j++) {
        addEdge(H, T(j, 1), k + j);
        for (int node = 2; node < m; node++) addEdge(H, T(j, node), T(j, node / 2));
        for (int i = j; i < k; i += 4) addEdge(H, T(j, (m + i / 4) / 2), i);
    }
    H.fixedCycle.clear();
    for (int i = 0; i < k; i++) H.fixedCycle.push_back(i);
    for (int i = 0; i < k; i++) { H.lo[i] = 1; H.hi[i] = 2; }   // triangle fibres on C
    H.fx = k; H.fy = k + 1; H.fxd = T(0, 1); H.fyd = T(1, 1);
}

static void stackHost(Host &H, int p, int k, int L) {
    // SD4 §0: p stacks, each source k-cycle + L rings of size 2k; receiver D of size p*k
    int per = k + 2 * k * L;
    int N = p * per + p * k;
    initHost(H, N);
    auto src = [&](int s, int j) { return s * per + j; };
    auto ring = [&](int s, int r, int x) { return s * per + k + (r - 1) * 2 * k + x; };
    auto Dv = [&](int t) { return p * per + t; };
    for (int s = 0; s < p; s++) {
        for (int j = 0; j < k; j++) addEdge(H, src(s, j), src(s, (j + 1) % k));
        for (int r = 1; r <= L; r++)
            for (int x = 0; x < 2 * k; x++) addEdge(H, ring(s, r, x), ring(s, r, (x + 1) % (2 * k)));
        for (int j = 0; j < k; j++) addEdge(H, src(s, j), ring(s, 1, 2 * j));
        for (int r = 1; r < L; r++)
            for (int j = 0; j < k; j++) addEdge(H, ring(s, r, 2 * j + 1), ring(s, r + 1, 2 * j));
    }
    for (int t = 0; t < p * k; t++) addEdge(H, Dv(t), Dv((t + 1) % (p * k)));
    // D word 0,1,...,p-1 repeated k times: occurrence j of i at position j*p+i
    for (int s = 0; s < p; s++)
        for (int j = 0; j < k; j++) addEdge(H, Dv(j * p + s), ring(s, L, 2 * j + 1));
}

static void collarHost(Host &H, int a, int b, int d, mt19937_64 &rng) {
    // SD1 shape without the finite kill swaps: hex torus, edges subdivided to length 3,
    // a depth-d binary tree hung at each subdivision vertex, one rim cycle through all leaves
    // interleaving the groups.
    Host T;
    hexTorus(T, a, b);
    vector<pair<int,int>> E;
    for (int v = 0; v < T.n; v++) for (int i = 0; i < 3; i++) if (v < T.adj[v][i]) E.push_back({v, T.adj[v][i]});
    int nb = T.n, ns = 2 * E.size();
    int tsz = (1 << (d + 1)) - 1;
    int N = nb + ns + ns * tsz;
    initHost(H, N);
    vector<vector<int>> groups;
    for (int k = 0; k < (int)E.size(); k++) {
        int s = nb + 2 * k, t = s + 1;
        addEdge(H, E[k].first, s); addEdge(H, s, t); addEdge(H, t, E[k].second);
        for (int z = 0; z < 2; z++) {
            int sub = s + z;
            int base = nb + ns + (2 * k + z) * tsz;
            addEdge(H, sub, base);
            for (int j = 1; j < tsz; j++) addEdge(H, base + j, base + (j - 1) / 2);
            vector<int> g;
            for (int j = (1 << d) - 1; j < tsz; j++) g.push_back(base + j);
            shuffle(g.begin(), g.end(), rng);
            groups.push_back(g);
        }
    }
    vector<int> rim;
    int gl = groups[0].size();
    for (int j = 0; j < gl; j++) for (int g = 0; g < (int)groups.size(); g++) rim.push_back(groups[g][j]);
    for (int i = 0; i < (int)rim.size(); i++) addEdge(H, rim[i], rim[(i + 1) % rim.size()]);
}


// ---------------------------------------------------------------- outside path with threaded near-antipodal pockets
static bool shortestCycleThrough(const Host &H, int w, const vector<char> &blocked, int Lmax, vector<int> &cyc) {
    int n = H.n;
    vector<int> d(n, -1), par(n, -1), br(n, -1);
    deque<int> q;
    d[w] = 0;
    q.push_back(w);
    int best = INT_MAX, ba = -1, bb = -1;
    while (!q.empty()) {
        int a = q.front(); q.pop_front();
        if (2 * d[a] + 1 >= best || 2 * d[a] + 1 > Lmax) break;
        for (int i = 0; i < 3; i++) {
            int b = H.adj[a][i];
            if (blocked[b] && b != w) continue;
            if (b == par[a]) continue;
            if (d[b] < 0) {
                d[b] = d[a] + 1; par[b] = a; br[b] = (a == w) ? b : br[a];
                q.push_back(b);
            } else if (b != w && a != w && br[a] != br[b]) {
                int L = d[a] + d[b] + 1;
                if (L < best) { best = L; ba = a; bb = b; }
            } else if (b != w && a == w) {
            }
        }
    }
    if (best > Lmax || ba < 0) return false;
    vector<int> p1, p2;
    for (int v = ba; v != w; v = par[v]) p1.push_back(v);
    for (int v = bb; v != w; v = par[v]) p2.push_back(v);
    cyc.clear();
    cyc.push_back(w);
    for (int i = (int)p1.size() - 1; i >= 0; i--) cyc.push_back(p1[i]);
    for (int i = 0; i < (int)p2.size(); i++) cyc.push_back(p2[i]);
    for (int i = 0; i < (int)cyc.size(); i++) assert(hasEdge(H, cyc[i], cyc[(i + 1) % cyc.size()]));
    set<int> sv(cyc.begin(), cyc.end());
    assert(sv.size() == cyc.size());
    return true;
}

static int thirdOff(const Host &H, int v, const vector<char> &onD) {
    int t = -1, c = 0;
    for (int i = 0; i < 3; i++) if (!onD[H.adj[v][i]]) { t = H.adj[v][i]; c++; }
    return c == 1 ? t : -1;
}

static vector<char> obPreblock;
static void buildOutside(const Host &H, int x0, int wantW, int Lmax, int radius, vector<char> &used) {
    int n = H.n;
    used.assign(n, 0);
    if ((int)obPreblock.size() == n) for (int v = 0; v < n; v++) if (obPreblock[v]) used[v] = 1;
    obVerts.clear(); obAdj.clear(); obW = 0;
    obVerts.push_back(x0);
    used[x0] = 1;
    int o = x0;
    int sum = 0, ones = 0;
    while (sum < wantW) {
        vector<int> d(n, -1), par(n, -1), order;
        deque<int> q;
        d[o] = 0; q.push_back(o);
        while (!q.empty()) {
            int a = q.front(); q.pop_front();
            if (a != o) order.push_back(a);
            if (d[a] >= radius) continue;
            for (int i = 0; i < 3; i++) {
                int b = H.adj[a][i];
                if (used[b] || d[b] >= 0) continue;
                d[b] = d[a] + 1; par[b] = a; q.push_back(b);
            }
        }
        bool ok = false;
        for (int ci = 0; ci < (int)order.size() && ci < 80 && !ok; ci++) {
            int w = order[ci];
            vector<char> blocked = used;
            vector<int> tp;
            for (int v = par[w]; v != o && v >= 0; v = par[v]) { blocked[v] = 1; tp.push_back(v); }
            vector<int> D;
            if (!shortestCycleThrough(H, w, blocked, Lmax, D)) continue;
            int L = D.size();
            int p = (L - 1) / 2;
            int delta = L - 2 * p;
            vector<char> onD(n, 0);
            for (int i = 0; i < L; i++) onD[D[i]] = 1;
            for (int dir = 0; dir < 2 && !ok; dir++) {
                vector<int> sa, la;
                if (dir == 0) {
                    for (int i = 0; i <= p; i++) sa.push_back(D[i]);
                    la.push_back(D[0]);
                    for (int i = L - 1; i >= p; i--) la.push_back(D[i]);
                } else {
                    sa.push_back(D[0]);
                    for (int i = L - 1; i >= L - p; i--) sa.push_back(D[i]);
                    for (int i = 0; i <= L - p; i++) la.push_back(D[i]);
                }
                int v = sa.back();
                assert(la.back() == v && la.front() == w);
                assert((int)la.size() - (int)sa.size() == delta);
                int t = thirdOff(H, v, onD);
                if (t < 0 || used[t] || blocked[t] || onD[t]) continue;
                int pw = par[w];
                if (pw < 0) continue;
                if (thirdOff(H, w, onD) != pw) continue;
                vector<int> path;
                for (int z = (int)tp.size() - 1; z >= 0; z--) path.push_back(tp[z]);
                for (int z = 0; z < (int)path.size(); z++) { obVerts.push_back(path[z]); used[path[z]] = 1; }
                for (int z = 0; z < (int)sa.size(); z++) obVerts.push_back(sa[z]);
                for (int z = 0; z < L; z++) used[D[z]] = 1;
                obVerts.push_back(t);
                used[t] = 1;
                Adj ad; ad.shortArc = sa; ad.longArc = la; ad.delta = delta;
                obAdj.push_back(ad);
                sum += delta;
                if (delta == 1) ones++;
                o = t;
                ok = true;
            }
        }
        if (!ok) break;
    }
    if ((int)obPreblock.size() == n) for (int v = 0; v < n; v++) if (obPreblock[v]) used[v] = 0;
    for (int i = 0; i + 1 < (int)obVerts.size(); i++) assert(hasEdge(H, obVerts[i], obVerts[i + 1]));
    {
        set<int> sv(obVerts.begin(), obVerts.end());
        assert(sv.size() == obVerts.size());
    }
    obStep2 = false;
    if (ones >= 1) obW = sum;
    else {
        vector<int> col(n, -1);
        bool bip = true;
        for (int s0 = 0; s0 < n && bip; s0++) if (col[s0] < 0) {
            col[s0] = 0;
            deque<int> qq; qq.push_back(s0);
            while (!qq.empty() && bip) {
                int a = qq.front(); qq.pop_front();
                for (int i = 0; i < 3; i++) {
                    int b = H.adj[a][i];
                    if (col[b] < 0) { col[b] = 1 - col[a]; qq.push_back(b); }
                    else if (col[b] == col[a]) bip = false;
                }
            }
        }
        if (bip && H.lo == vector<int>(n, 0)) { obW = sum; obStep2 = true; }
        else obW = 0;
    }
}

static vector<vector<int>> sourceCyclesMasked(const Host &H, const vector<char> &mask, int want, int minLen, mt19937_64 &rng) {
    vector<vector<int>> out;
    set<vector<int>> seenKeys;
    int n = H.n;
    vector<int> freeV;
    for (int v = 0; v < n; v++) if (!mask[v]) freeV.push_back(v);
    if (freeV.empty()) return out;
    for (int attempt = 0; attempt < 40 && (int)out.size() < want * 4; attempt++) {
        int s0 = freeV[rng() % freeV.size()];
        vector<int> par(n, -1), depth(n, -1);
        vector<array<int,2>> stk;
        depth[s0] = 0;
        stk.push_back({s0, 0});
        vector<vector<int>> nb(n);
        for (int v = 0; v < n; v++) { nb[v] = H.adj[v]; shuffle(nb[v].begin(), nb[v].end(), rng); }
        vector<pair<int,int>> back;
        while (!stk.empty()) {
            int v = stk.back()[0];
            int &i = stk.back()[1];
            if (i < 3) {
                int u = nb[v][i++];
                if (mask[u]) continue;
                if (depth[u] < 0) { depth[u] = depth[v] + 1; par[u] = v; stk.push_back({u, 0}); }
                else if (u != par[v] && depth[u] < depth[v]) back.push_back({v, u});
            } else stk.pop_back();
        }
        for (int k = 0; k < (int)back.size(); k++) {
            int v = back[k].first, u = back[k].second;
            int L = depth[v] - depth[u] + 1;
            if (L < minLen) continue;
            vector<int> cyc;
            int w = v;
            while (w != u) { cyc.push_back(w); w = par[w]; }
            cyc.push_back(u);
            vector<int> key = cyc;
            sort(key.begin(), key.end());
            if (seenKeys.count(key)) continue;
            seenKeys.insert(key);
            out.push_back(cyc);
        }
    }
    sort(out.begin(), out.end(), [](const vector<int> &a, const vector<int> &b) { return a.size() > b.size(); });
    vector<vector<int>> pick;
    int m = out.size();
    for (int t = 0; t < want && t < m; t++) {
        int idx = (t < want / 2) ? t : (int)(rng() % m);
        pick.push_back(out[idx]);
    }
    return pick;
}

static Stats runOutsideBank(Host &H, int nStarts, int nCycles, int wantW, int Lmax, const vector<int> &avals, mt19937_64 &rng, int &bestPockets, int &bestW, int &bestBo) {
    Stats st;
    onCidx.assign(H.n, -1);
    bestPockets = 0; bestW = 0; bestBo = 0;
    for (int sidx = 0; sidx < nStarts && !(st.wsLiteral && st.wsRobust); sidx++) {
        int x0 = rng() % H.n;
        obPreblock.clear();
        if (!H.fixedCycle.empty() && sidx == 0 && H.fx >= 0) {
            x0 = H.fx;
            obPreblock.assign(H.n, 0);
            for (int i = 0; i < (int)H.fixedCycle.size(); i++) obPreblock[H.fixedCycle[i]] = 1;
        }
        vector<char> used;
        buildOutside(H, x0, wantW, Lmax, 8, used);
        obPreblock.clear();
        if ((int)obAdj.size() > bestPockets) { bestPockets = obAdj.size(); bestW = obW; bestBo = (int)obVerts.size() - 1; }
        if (obW <= 0) continue;
        reservedV = used;
        int x = obVerts.front(), y = obVerts.back();
        vector<vector<int>> cycles = sourceCyclesMasked(H, used, nCycles, 6, rng);
        if (!H.fixedCycle.empty()) {
            bool clash = false;
            for (int i = 0; i < (int)H.fixedCycle.size(); i++) if (used[H.fixedCycle[i]]) clash = true;
            if (!clash) cycles.insert(cycles.begin(), H.fixedCycle);
        }
        for (int ci = 0; ci < (int)cycles.size() && !(st.wsLiteral && st.wsRobust); ci++) {
            vector<int> xs, ys;
            for (int i = 0; i < 3; i++) {
                int a = H.adj[x][i], b = H.adj[y][i];
                if (!used[a]) xs.push_back(a);
                if (!used[b]) ys.push_back(b);
            }
            for (int a1 = 0; a1 < (int)xs.size(); a1++) for (int b1 = 0; b1 < (int)ys.size(); b1++) {
                Config cf;
                cf.C = cycles[ci]; cf.x = x; cf.y = y; cf.xd = xs[a1]; cf.yd = ys[b1];
                evalConfig(H, cf, avals, 2, rng, st, false);
            }
        }
        reservedV.clear();
    }
    obW = -1;
    return st;
}

// ---------------------------------------------------------------- driver
static Stats runHost(Host &H, int nCycles, int nRecv, int nSeeds, const vector<int> &avals, mt19937_64 &rng) {
    Stats st;
    onCidx.assign(H.n, -1);
    vector<vector<int>> cycles;
    if (!H.fixedCycle.empty()) cycles.push_back(H.fixedCycle);
    vector<vector<int>> more = sourceCycles(H, nCycles, 6, rng);
    for (int i = 0; i < (int)more.size(); i++) cycles.push_back(more[i]);
    for (int ci = 0; ci < (int)cycles.size(); ci++) {
        const vector<int> &C = cycles[ci];
        vector<char> on(H.n, 0);
        for (int i = 0; i < (int)C.size(); i++) on[C[i]] = 1;
        vector<pair<int,int>> recv;
        if (ci == 0 && H.fx >= 0 && H.fy >= 0) recv.push_back({H.fx, H.fy});
        vector<pair<int,int>> cand;
        for (int v = 0; v < H.n; v++) if (!on[v]) for (int i = 0; i < 3; i++) {
            int u = H.adj[v][i];
            if (v < u && !on[u]) cand.push_back({v, u});
        }
        shuffle(cand.begin(), cand.end(), rng);
        for (int i = 0; i < (int)cand.size() && (int)recv.size() < nRecv + (ci == 0 && H.fx >= 0 && H.fy >= 0 ? 1 : 0); i++) recv.push_back(cand[i]);
        for (int ri = 0; ri < (int)recv.size(); ri++) {
            int x = recv[ri].first, y = recv[ri].second;
            vector<int> xs, ys;
            for (int i = 0; i < 3; i++) { if (H.adj[x][i] != y) xs.push_back(H.adj[x][i]); if (H.adj[y][i] != x) ys.push_back(H.adj[y][i]); }
            if (ci == 0 && ri == 0 && H.fx >= 0 && H.fy >= 0) { xs.assign(1, H.fxd); ys.assign(1, H.fyd); }
            for (int a1 = 0; a1 < (int)xs.size(); a1++) for (int b1 = 0; b1 < (int)ys.size(); b1++) {
                Config cf;
                cf.C = C; cf.x = x; cf.y = y; cf.xd = xs[a1]; cf.yd = ys[b1];
                evalConfig(H, cf, avals, nSeeds, rng, st, false);
            }
        }
    }
    return st;
}

static int selftest() {
    mt19937_64 rng(641101);
    // 1. SD5 binary ring control: must reproduce a power through the mechanism and literal (WS)
    {
        Host H;
        binaryRing(H, 256);
        assert(isSimpleCubic(H));
        onCidx.assign(H.n, -1);
        Stats st;
        Config cf;
        cf.C = H.fixedCycle; cf.x = H.fx; cf.y = H.fy; cf.xd = H.fxd; cf.yd = H.fyd;
        vector<int> av = {6};
        evalConfig(H, cf, av, 1, rng, st, true);
        printf("selftest ring256: seeds=%lld ws=%d [%s] sd5=%d [%s] full=%d minG=%d maxDec=%d\n",
               st.seedsFound, (int)st.wsLiteral, st.wsWitness.c_str(), (int)st.sd5Exact, st.sd5Witness.c_str(),
               (int)st.fullExact, st.minG, st.maxDec);
        assert(st.seedsFound == 1 && st.wsLiteral && st.sd5Exact && st.fullExact);
        assert(st.bestB == 6);
    }
    // 2. plain hex torus: no decoration -> W=0 so literal (WS) can never hold; exact SD5 fine=0
    {
        Host H;
        hexTorus(H, 8, 8);
        assert(isSimpleCubic(H) && girth(H) == 6);
        vector<int> av = {1, 2, 4};
        Stats st = runHost(H, 4, 6, 2, av, rng);
        printf("selftest plain hex 8x8: configs=%lld seeds=%lld ws=%d sd5=%d full=%d minG=%d deficit=%d\n",
               st.configs, st.seedsFound, (int)st.wsLiteral, (int)st.sd5Exact, (int)st.fullExact, st.minG, st.bestDeficit);
        assert(!st.wsLiteral);
        assert(st.maxDec == 0);
    }
    // 3. cyclic connectivity checker: prism (C3 x K2) has a cyclic 3-cut; K_{3,3} and Petersen are c4ec
    {
        Host P; initHost(P, 6);
        int e1[9][2] = {{0,1},{1,2},{2,0},{3,4},{4,5},{5,3},{0,3},{1,4},{2,5}};
        for (int i = 0; i < 9; i++) addEdge(P, e1[i][0], e1[i][1]);
        assert(isSimpleCubic(P) && !cyclic4ec(P));
        Host K; initHost(K, 6);
        for (int i = 0; i < 3; i++) for (int j = 3; j < 6; j++) addEdge(K, i, j);
        assert(isSimpleCubic(K) && cyclic4ec(K));
        Host Pe; initHost(Pe, 10);
        for (int i = 0; i < 5; i++) { addEdge(Pe, i, (i + 1) % 5); addEdge(Pe, i, i + 5); addEdge(Pe, 5 + i, 5 + (i + 2) % 5); }
        assert(isSimpleCubic(Pe) && cyclic4ec(Pe) && girth(Pe) == 5);
        ll nodes;
        // Petersen has cycles 5,6,8,9: power 8 must be found
        ll gp = groundTruth(Pe, 64, 1000000, nodes);
        assert(gp == 8);
        // K_{3,3}: 4-cycles
        assert(groundTruth(K, 64, 1000000, nodes) == 4);
        printf("selftest connectivity/girth/ground truth: ok (Petersen power %lld)\n", gp);
    }
    // 4. SD4 stack builds cubic and c4ec at small size
    {
        Host H;
        stackHost(H, 2, 5, 2);
        assert(isSimpleCubic(H));
        assert(cyclic4ec(H));
        printf("selftest stack(2,5,2): n=%d cubic c4ec ok\n", H.n);
    }
    // 5. outside bank of threaded near-antipodal pockets on plain random hosts: a verified witness must appear
    {
        int wit = 0;
        for (int h = 0; h < 3; h++) {
            mt19937_64 r2(5 * 1000003ULL + h);
            Host H;
            bool ok = randomCubic(H, 1600, 5, r2, 4000);
            assert(ok);
            vector<int> av = {1, 2, 3, 5, 8};
            int bp, bw, bb;
            Stats st = runOutsideBank(H, 4, 10, 50, 14, av, r2, bp, bw, bb);
            if (st.wsLiteral) { wit++; printf("selftest outside bank host %d: %s\n", h, st.wsWitness.c_str()); }
        }
        assert(wit >= 1);
    }
    printf("ALL SELFTESTS PASSED\n");
    return 0;
}

int main(int argc, char **argv) {
    if (argc >= 2 && string(argv[1]) == "selftest") return selftest();
    if (argc < 7) {
        fprintf(stderr, "usage: ws_mech selftest | ws_mech batch <family> <nhosts> <seed> <part> <nparts> [params]\n");
        return 1;
    }
    string fam = argv[2];
    int nh = atoi(argv[3]);
    ll seed = atoll(argv[4]);
    int part = atoi(argv[5]), nparts = atoi(argv[6]);
    vector<string> prm;
    for (int i = 7; i < argc; i++) prm.push_back(argv[i]);
    auto P = [&](int i, double d) { return i < (int)prm.size() ? atof(prm[i].c_str()) : d; };
    int nCycles = 6, nRecv = 10, nSeeds = 2;
    vector<int> avals = {1, 2, 3, 5, 8};
    if (getenv("WS_NCYC")) nCycles = atoi(getenv("WS_NCYC"));
    if (getenv("WS_NRECV")) nRecv = atoi(getenv("WS_NRECV"));
    if (getenv("WS_AMAX")) {
        int am = atoi(getenv("WS_AMAX"));
        avals.clear();
        for (int a = 1; a <= am; a = (a < 4) ? a + 1 : a * 2) avals.push_back(a);
    }
    int gtCapEnv = getenv("WS_GTCAP") ? atoi(getenv("WS_GTCAP")) : 20000000;
    for (int h = 0; h < nh; h++) {
        if (h % nparts != part) continue;
        mt19937_64 rng(seed * 1000003ULL + h);
        Host H;
        char nm[200];
        double rho = 0;
        if (fam == "random") {
            int n = (int)P(0, 100);
            int gmin = (int)P(1, 5);
            rho = P(2, 0.2);
            int kind = (int)P(3, 0);
            bool ok = false;
            for (int t = 0; t < 50 && !ok; t++) {
                if (!randomCubic(H, n, gmin, rng, 4000)) continue;
                ok = (n > 120) ? true : cyclic4ec(H);
            }
            if (!ok) { printf("host %d: generation failed\n", h); continue; }
            decorate(H, rho, rng, kind);
            snprintf(nm, sizeof nm, "random n=%d g>=%d rho=%.3f kind=%d", n, gmin, rho, kind);
        } else if (fam == "hex") {
            int a = (int)P(0, 8), b = (int)P(1, 8);
            rho = P(2, 0.2);
            hexTorus(H, a, b);
            decorate(H, rho, rng, (int)P(3, 0));
            snprintf(nm, sizeof nm, "hex a=%d b=%d rho=%.3f", a, b, rho);
        } else if (fam == "hexcomb") {
            int a = (int)P(0, 60), b = (int)P(1, 60), T = (int)P(2, 10), sp = (int)P(3, 2), hh = (int)P(4, 16), tw = (int)P(5, 1);
            hexComb(H, a, b, 3, 3, T, sp, hh, tw);
            snprintf(nm, sizeof nm, "hexcomb a=%d b=%d T=%d sp=%d h=%d tw=%d L_C=%d", a, b, T, sp, hh, tw, (int)H.fixedCycle.size());
        } else if (fam == "stack") {
            int p = (int)P(0, 3), k = (int)P(1, 6), L = (int)P(2, 3);
            rho = P(3, 0.2);
            stackHost(H, p, k, L);
            decorate(H, rho, rng, (int)P(4, 0));
            snprintf(nm, sizeof nm, "stack p=%d k=%d L=%d rho=%.3f", p, k, L, rho);
        } else if (fam == "collar") {
            int a = (int)P(0, 4), b = (int)P(1, 4), d = (int)P(2, 3);
            rho = P(3, 0.0);
            collarHost(H, a, b, d, rng);
            decorate(H, rho, rng, 0);
            snprintf(nm, sizeof nm, "collar a=%d b=%d d=%d rho=%.3f", a, b, d, rho);
        } else if (fam == "g6") {
            static vector<string> lines;
            if (lines.empty()) {
                ifstream in(prm[0].c_str());
                string s;
                while (getline(in, s)) if (!s.empty()) lines.push_back(s);
            }
            if (h >= (int)lines.size()) break;
            string s = lines[h];
            int nn = s[0] - 63;
            initHost(H, nn);
            int bit = 0;
            for (int j = 1; j < nn; j++) for (int i = 0; i < j; i++) {
                int byte = 1 + bit / 6, off = 5 - bit % 6;
                if (((s[byte] - 63) >> off) & 1) addEdge(H, i, j);
                bit++;
            }
            if (!isSimpleCubic(H)) { printf("host %d: not cubic\n", h); continue; }
            if (!cyclic4ec(H)) continue;
            rho = P(1, 1.0);
            decorate(H, rho, rng, 0);
            snprintf(nm, sizeof nm, "g6 n=%d rho=%.3f", nn, rho);
        } else if (fam == "ring") {
            int k = (int)P(0, 256);
            binaryRing(H, k);
            snprintf(nm, sizeof nm, "ring k=%d", k);
        } else { fprintf(stderr, "unknown family\n"); return 1; }
        assert(isSimpleCubic(H));
        int gi = girth(H);
        auto t0 = chrono::steady_clock::now();
        Stats st;
        int obP = 0, obWW = 0, obB = 0;
        bool outsideMode = getenv("WS_MODE") && string(getenv("WS_MODE")) == "outside";
        if (outsideMode) {
            int wantW = getenv("WS_WANTW") ? atoi(getenv("WS_WANTW")) : 120;
            int Lmax = getenv("WS_LMAX") ? atoi(getenv("WS_LMAX")) : 14;
            st = runOutsideBank(H, 4, nCycles, wantW, Lmax, avals, rng, obP, obWW, obB);
        } else st = runHost(H, nCycles, nRecv, nSeeds, avals, rng);
        ll nodes = 0;
        ll gt = groundTruth(H, 64, (ll)gtCapEnv, nodes);
        double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        printf("host %d | %s | n=%d girth=%d | configs=%lld seeds=%lld | WS=%d robust=%d SD5exact=%d fineHit=%d full=%d | minG=%d maxDec=%d deficit=%d (B=%d A=%d) | gtPower=%lld nodes=%lld | %.1fs\n",
               h, nm, H.n, gi, st.configs, st.seedsFound, (int)st.wsLiteral, (int)st.wsRobust, (int)st.sd5Exact, (int)st.sd5FineHit, (int)st.fullExact,
               st.minG == INT_MAX ? -1 : st.minG, st.maxDec, st.bestDeficit == INT_MAX ? -1 : st.bestDeficit,
               st.bestB == INT_MAX ? -1 : st.bestB, st.bestA == INT_MAX ? -1 : st.bestA, gt, nodes, sec);
        if (outsideMode) printf("   outside bank: best threaded pockets=%d W'=%d baseline=%d\n", obP, obWW, obB);
        if (st.wsLiteral) printf("   WS witness: %s\n", st.wsWitness.c_str());
        if (st.wsRobust) printf("   robust: %s\n", st.robustWitness.c_str());
        if (st.sd5Exact) printf("   SD5 witness: %s\n", st.sd5Witness.c_str());
        fflush(stdout);
    }
    return 0;
}
