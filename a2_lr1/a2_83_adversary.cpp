// a2-83 (A2-1): adversary for uniform APEX-B at width t (pathwidth model).
// Builds pieces vertex by vertex along a path decomposition of width <= t.
// A piece Q is kept only if:
//   (1) no cycle of length 4, 8, 16, 32 (exact, by a path-decomposition DP on
//       partial linear forests; checked incrementally at every edge);
//   (2) SM-local: every connected induced subgraph U with min degree >= 2 and at
//       most three degree-2 vertices is one of the six E graphs (exact search,
//       seeded at each new vertex);
//   (3) hubs (degree >= 4) pairwise nonadjacent, max degree <= Dmax;
//   (4) finished pieces: every vertex degree >= 2, ports (degree 2) between
//       4 and emax, at least hubmin hubs, and the fresh-cap tests: adding r <= 2
//       fresh vertices on disjoint port sets of size 2 or 3 with resulting
//       deficit <= 3 must create a dyadic cycle or give an E graph.
// Modes:  selftest | search t emax Dmax hubmin seed nodes restarts [spokeFrac]
// Every result line is reproducible from its seed. Exit 0 on success.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
typedef uint64_t Key;

static const int MAXN = 64;
static const int MAXSLOT = 14;
static const u64 DYAD = (1ULL << 4) | (1ULL << 8) | (1ULL << 16) | (1ULL << 32);

// ---------------------------------------------------------------- graph6 / E
struct SG { int n; vector<u64> adj; };

SG fromG6(const string& s) {
    SG g; g.n = s[0] - 63; g.adj.assign(g.n, 0);
    vector<int> bits;
    for (size_t i = 1; i < s.size(); i++) {
        int c = s[i] - 63;
        for (int b = 5; b >= 0; b--) bits.push_back((c >> b) & 1);
    }
    int k = 0;
    for (int j = 1; j < g.n; j++)
        for (int i = 0; i < j; i++) {
            if (bits[k++]) { g.adj[i] |= 1ULL << j; g.adj[j] |= 1ULL << i; }
        }
    return g;
}

string toG6(int n, const u64* adj) {
    string s; s.push_back((char)(n + 63));
    int acc = 0, cnt = 0;
    for (int j = 1; j < n; j++)
        for (int i = 0; i < j; i++) {
            acc = (acc << 1) | ((adj[i] >> j) & 1);
            if (++cnt == 6) { s.push_back((char)(acc + 63)); acc = 0; cnt = 0; }
        }
    if (cnt) { acc <<= (6 - cnt); s.push_back((char)(acc + 63)); }
    return s;
}

vector<SG> EBANK;
const char* EG6[6] = {"Bw", "FQtd?", "FQnB?", "N?@@?aGpB?B?AWCoCo?", "GCQbeW", "GCQeJo"};

// Is the induced subgraph of `adj` on vertex list `vs` isomorphic to b?
bool isoTo(const vector<int>& vs, const u64* adj, const SG& b) {
    int n = vs.size();
    if (n != b.n) return false;
    vector<int> dA(n), dB(n);
    u64 U = 0; for (int v : vs) U |= 1ULL << v;
    int eA = 0, eB = 0;
    for (int i = 0; i < n; i++) { dA[i] = __builtin_popcountll(adj[vs[i]] & U); eA += dA[i]; }
    for (int i = 0; i < n; i++) { dB[i] = __builtin_popcountll(b.adj[i]); eB += dB[i]; }
    if (eA != eB) return false;
    vector<int> sa = dA, sb = dB; sort(sa.begin(), sa.end()); sort(sb.begin(), sb.end());
    if (sa != sb) return false;
    // BFS order on b
    vector<int> ord; vector<int> seen(n, 0);
    for (int s = 0; s < n; s++) if (!seen[s]) {
        seen[s] = 1; ord.push_back(s);
        for (size_t h = ord.size() - 1; h < ord.size(); h++) {
            int x = ord[h];
            for (int y = 0; y < n; y++) if (((b.adj[x] >> y) & 1) && !seen[y]) { seen[y] = 1; ord.push_back(y); }
        }
    }
    vector<int> mp(n, -1), used(n, 0);
    // adjacency of A in local indices
    vector<u64> la(n, 0);
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if ((adj[vs[i]] >> vs[j]) & 1) la[i] |= 1ULL << j;
    function<bool(int)> rec = [&](int k) -> bool {
        if (k == n) return true;
        int x = ord[k];
        for (int c = 0; c < n; c++) {
            if (used[c] || dA[c] != dB[x]) continue;
            bool ok = true;
            for (int q = 0; q < k && ok; q++) {
                int y = ord[q];
                bool eb = (b.adj[x] >> y) & 1;
                bool ea = (la[c] >> mp[y]) & 1;
                if (eb != ea) ok = false;
            }
            if (!ok) continue;
            mp[x] = c; used[c] = 1;
            if (rec(k + 1)) return true;
            used[c] = 0; mp[x] = -1;
        }
        return false;
    };
    return rec(0);
}

bool isE(const vector<int>& vs, const u64* adj) {
    for (auto& b : EBANK) if (isoTo(vs, adj, b)) return true;
    return false;
}

// ---------------------------------------------------------------- cycle DP
// State: per slot 4 bits: 0 empty/unused, 1 internal (degree 2), 2+j endpoint
// whose path partner sits in slot j. Value: bitset of total partial lengths.
static inline int code(Key k, int s) { return (int)((k >> (4 * s)) & 15); }
static inline Key setc(Key k, int s, int c) { return (k & ~((Key)15 << (4 * s))) | ((Key)c << (4 * s)); }

struct CycleDP {
    int slotv[MAXSLOT];
    int vslot[MAXN + 4];
    vector<pair<Key, u64>> st; // sorted by key, unique
    CycleDP() { clear(); }
    void clear() {
        for (int i = 0; i < MAXSLOT; i++) slotv[i] = -1;
        for (int i = 0; i < MAXN + 4; i++) vslot[i] = -1;
        st.clear(); st.push_back({0, 1ULL});
    }
    int frontier() const { int c = 0; for (int i = 0; i < MAXSLOT; i++) if (slotv[i] >= 0) c++; return c; }
    bool introduce(int v) {
        for (int s = 0; s < MAXSLOT; s++) if (slotv[s] < 0) { slotv[s] = v; vslot[v] = s; return true; }
        return false;
    }
    static void normalize(vector<pair<Key, u64>>& a) {
        sort(a.begin(), a.end(), [](const pair<Key,u64>& x, const pair<Key,u64>& y){ return x.first < y.first; });
        size_t w = 0;
        for (size_t i = 0; i < a.size(); i++) {
            if (w && a[w - 1].first == a[i].first) a[w - 1].second |= a[i].second;
            else a[w++] = a[i];
        }
        a.resize(w);
    }
    // returns bitset of lengths of cycles whose last processed edge is uv
    u64 addEdge(int u, int v) {
        int su = vslot[u], sv = vslot[v];
        assert(su >= 0 && sv >= 0 && su != sv);
        u64 cyc = 0;
        vector<pair<Key, u64>> out; out.reserve(st.size() * 2);
        for (auto& kv : st) {
            Key k = kv.first; u64 b = kv.second;
            out.push_back(kv);
            int cu = code(k, su), cv = code(k, sv);
            if (cu == 1 || cv == 1) continue;
            u64 nb = b << 1;
            if (cu == 0 && cv == 0) {
                if (!nb) continue;
                Key nk = setc(setc(k, su, 2 + sv), sv, 2 + su);
                out.push_back({nk, nb});
            } else if (cu >= 2 && cv == 0) {
                if (!nb) continue;
                int p = cu - 2;
                Key nk = setc(setc(setc(k, su, 1), sv, 2 + p), p, 2 + sv);
                out.push_back({nk, nb});
            } else if (cu == 0 && cv >= 2) {
                if (!nb) continue;
                int p = cv - 2;
                Key nk = setc(setc(setc(k, sv, 1), su, 2 + p), p, 2 + su);
                out.push_back({nk, nb});
            } else {
                int pu = cu - 2, pv = cv - 2;
                if (pu == sv) {
                    assert(pv == su);
                    bool other = false;
                    for (int s = 0; s < MAXSLOT; s++) if (s != su && s != sv && code(k, s) >= 2) { other = true; break; }
                    if (!other) cyc |= nb;
                } else {
                    if (!nb) continue;
                    Key nk = setc(setc(setc(setc(k, su, 1), sv, 1), pu, 2 + pv), pv, 2 + pu);
                    out.push_back({nk, nb});
                }
            }
        }
        normalize(out);
        st.swap(out);
        return cyc;
    }
    void forget(int v) {
        int s = vslot[v];
        assert(s >= 0);
        vector<pair<Key, u64>> out; out.reserve(st.size());
        for (auto& kv : st) {
            int c = code(kv.first, s);
            if (c >= 2) continue;
            out.push_back({setc(kv.first, s, 0), kv.second});
        }
        normalize(out);
        st.swap(out);
        slotv[s] = -1; vslot[v] = -1;
    }
};

// Full spectrum of an arbitrary graph (n <= 64) under a vertex order; forget a
// vertex once all its neighbours have been introduced. Returns cycle lengths
// (bits 3..63). Fails (returns ~0) if the frontier exceeds MAXSLOT.
u64 spectrumOrder(int n, const u64* adj, const vector<int>& order) {
    vector<int> pos(n, -1);
    for (size_t i = 0; i < order.size(); i++) pos[order[i]] = i;
    vector<int> lastNb(n, -1);
    for (int v = 0; v < n; v++) {
        int m = pos[v];
        for (int u = 0; u < n; u++) if ((adj[v] >> u) & 1) m = max(m, pos[u]);
        lastNb[v] = m;
    }
    CycleDP dp; u64 cyc = 0;
    for (size_t i = 0; i < order.size(); i++) {
        int v = order[i];
        if (!dp.introduce(v)) return ~0ULL;
        for (size_t j = 0; j < i; j++) {
            int u = order[j];
            if (((adj[v] >> u) & 1) && dp.vslot[u] >= 0) cyc |= dp.addEdge(u, v);
        }
        for (size_t j = 0; j <= i; j++) {
            int u = order[j];
            if (dp.vslot[u] >= 0 && lastNb[u] <= (int)i) dp.forget(u);
        }
    }
    return cyc;
}

// greedy min-frontier order
vector<int> greedyOrder(int n, const u64* adj) {
    vector<int> order; u64 done = 0;
    for (int it = 0; it < n; it++) {
        int best = -1, bscore = INT_MAX;
        for (int v = 0; v < n; v++) if (!((done >> v) & 1)) {
            // score: frontier size after adding v
            u64 nd = done | (1ULL << v);
            int f = 0;
            for (int u = 0; u < n; u++) if ((nd >> u) & 1) if (adj[u] & ~nd) f++;
            int conn = __builtin_popcountll(adj[v] & done);
            int sc = f * 16 - conn;
            if (it == 0) sc = __builtin_popcountll(adj[v]);
            if (sc < bscore) { bscore = sc; best = v; }
        }
        order.push_back(best); done |= 1ULL << best;
    }
    return order;
}

u64 spectrum(int n, const u64* adj) {
    vector<int> o = greedyOrder(n, adj);
    return spectrumOrder(n, adj, o);
}

// brute force (self-test only)
u64 bruteSpectrum(int n, const u64* adj) {
    u64 cyc = 0;
    // cycles with minimum vertex s
    for (int s = 0; s < n; s++) {
        vector<int> stk; u64 vis = 1ULL << s;
        function<void(int, int)> dfs = [&](int v, int len) {
            for (int u = 0; u < n; u++) if ((adj[v] >> u) & 1) {
                if (u == s && len >= 2) cyc |= (len + 1 < 64) ? (1ULL << (len + 1)) : 0;
                else if (u > s && !((vis >> u) & 1)) { vis |= 1ULL << u; dfs(u, len + 1); vis &= ~(1ULL << u); }
            }
        };
        dfs(s, 0);
    }
    return cyc;
}

// ---------------------------------------------------------------- SM cores
// Exists connected induced U containing v, min deg_U >= 2, at most 3 vertices
// of deg_U == 2, not isomorphic to an E graph?  (deg_U computed in G[U].)
struct CoreSearch {
    const u64* adj; u64 ALL; long long work; long long cap; bool capped;
    vector<int> witness;
    bool rec(u64 IN, u64 OUT) {
        if (++work > cap) { capped = true; return false; }
        u64 avail = ALL & ~OUT;
        int low = 0, pick = -1, pslack = 1 << 30;
        for (u64 m = IN; m; m &= m - 1) {
            int x = __builtin_ctzll(m);
            int md = __builtin_popcountll(adj[x] & avail);
            if (md < 2) return false;
            if (md == 2) low++;
            u64 und = adj[x] & avail & ~IN;
            if (und) { int sl = md - 2; if (sl < pslack) { pslack = sl; pick = x; } }
        }
        if (low > 3) return false;
        if (pick < 0) {
            if (low <= 2) { witness.clear(); for (u64 m = IN; m; m &= m - 1) witness.push_back(__builtin_ctzll(m)); return true; }
            vector<int> vs; for (u64 m = IN; m; m &= m - 1) vs.push_back(__builtin_ctzll(m));
            if (vs.size() > 15 || !isE(vs, adj)) { witness = vs; return true; }
            return false;
        }
        u64 und = adj[pick] & avail & ~IN;
        int w = __builtin_ctzll(und);
        if (rec(IN | (1ULL << w), OUT)) return true;
        if (rec(IN, OUT | (1ULL << w))) return true;
        return false;
    }
};

// returns 1 forbidden core found, 0 none, -1 capped (treated as reject by caller)
int forbiddenCoreWith(int n, const u64* adj, int v, long long cap, vector<int>* wit = nullptr) {
    CoreSearch cs; cs.adj = adj; cs.ALL = (n == 64) ? ~0ULL : ((1ULL << n) - 1); cs.work = 0; cs.cap = cap; cs.capped = false;
    bool f = cs.rec(1ULL << v, 0);
    if (wit) *wit = cs.witness;
    if (f) return 1;
    if (cs.capped) return -1;
    return 0;
}

int anyForbiddenCore(int n, const u64* adj, long long cap) {
    // cores containing v with all members >= v? simpler: all seeds
    for (int v = 0; v < n; v++) { int r = forbiddenCoreWith(n, adj, v, cap); if (r) return r; }
    return 0;
}

// ---------------------------------------------------------------- cap tests
// Q: n vertices; ports = degree-2 vertices. For r in {1,2} fresh vertices on
// disjoint port sets of size 2 or 3 with deficit(Q') <= 3, Q' must contain a
// dyadic cycle or be an E graph. Returns number of failing configurations.
struct CapResult { int tested = 0, failing = 0; string firstFail; };

CapResult capTests(int n, const u64* adj, bool pairOnly = false) {
    CapResult R;
    vector<int> P;
    for (int v = 0; v < n; v++) if (__builtin_popcountll(adj[v]) == 2) P.push_back(v);
    int e = P.size();
    vector<vector<int>> sets;
    int ps = P.size();
    for (int a = 0; a < ps; a++) for (int b = a + 1; b < ps; b++) {
        sets.push_back({P[a], P[b]});
        for (int c = b + 1; c < ps; c++) sets.push_back({P[a], P[b], P[c]});
    }
    auto evalCfg = [&](const vector<vector<int>>& cfg) {
        int m = n + cfg.size();
        if (m > MAXN) return;
        u64 A[MAXN]; for (int i = 0; i < n; i++) A[i] = adj[i];
        for (size_t i = 0; i < cfg.size(); i++) {
            int f = n + i; A[f] = 0;
            for (int p : cfg[i]) { A[f] |= 1ULL << p; A[p] |= 1ULL << f; }
        }
        int def = 0; for (int i = 0; i < m; i++) def += max(0, 3 - __builtin_popcountll(A[i]));
        if (def > 3) return;
        R.tested++;
        u64 sp = spectrum(m, A);
        if (sp == ~0ULL) { R.failing++; if (R.firstFail.empty()) R.firstFail = "frontier"; return; }
        if (sp & DYAD) return;
        if (def == 3 && m <= 15) {
            vector<int> vs(m); iota(vs.begin(), vs.end(), 0);
            if (isE(vs, A)) return;
        }
        R.failing++;
        if (R.firstFail.empty()) {
            string s; for (auto& c : cfg) { s += "{"; for (int p : c) s += to_string(p) + ","; s += "}"; }
            R.firstFail = s;
        }
    };
    for (auto& s : sets) if (!pairOnly || s.size() == 2) evalCfg({s});
    if (pairOnly) return R;
    for (size_t i = 0; i < sets.size(); i++) for (size_t j = i + 1; j < sets.size(); j++) {
        u64 a = 0, b = 0; for (int p : sets[i]) a |= 1ULL << p; for (int p : sets[j]) b |= 1ULL << p;
        if (a & b) continue;
        evalCfg({sets[i], sets[j]});
    }
    (void)e;
    return R;
}

// ---------------------------------------------------------------- search
struct Search {
    int t, emax, Dmax, hubmin; double spokeFrac;
    long long nodeCap, nodes = 0; long long coreCap = 2000000;
    mt19937_64 rng;
    // graph
    int n = 0; u64 adj[MAXN]; int deg[MAXN];
    vector<int> active; int ports = 0;
    vector<CycleDP> dpStack;
    int bestN = 0; string bestG6; string bestInfo;
    int deepestPrefix = 0;
    map<int, long long> finishedBySize, prefixBySize;
    long long capRejects = 0, coreCapHits = 0;

    bool hubConflict(int v) {
        if (deg[v] >= 4) for (u64 m = adj[v]; m; m &= m - 1) { int u = __builtin_ctzll(m); if (deg[u] >= 4) return true; }
        return false;
    }

    void finishPiece() {
        // all vertices retired; evaluate
        int hubs = 0, spokes = 0, maxd = 0;
        for (int v = 0; v < n; v++) { if (deg[v] >= 4) { hubs++; spokes += deg[v]; } maxd = max(maxd, deg[v]); }
        if (ports < 4 || hubs < hubmin) return;
        if (apexConn) { // H4P model: piece minus the apex must stay connected
            u64 ALL = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
            u64 rest = ALL & ~1ULL; if (!rest) return;
            int s0 = __builtin_ctzll(rest); u64 seen = 1ULL << s0, fr = seen;
            while (fr) { u64 nf = 0; for (u64 m = fr; m; m &= m - 1) nf |= adj[__builtin_ctzll(m)]; nf &= rest & ~seen; seen |= nf; fr = nf; }
            if (seen != rest) return;
        }
        if (spokes < spokeFrac * n) return;
        finishedBySize[n]++;            // closable candidates (before cap tests)
        if (n <= bestN) return;         // cap tests only for a new record size
        CapResult cr = capTests(n, adj);
        if (cr.failing) { capRejects++; return; }
        {
            bestN = n; bestG6 = toG6(n, adj);
            u64 sp = spectrum(n, adj);
            string cl; for (int L = 3; L < 64; L++) if ((sp >> L) & 1) cl += to_string(L) + " ";
            char buf[256]; snprintf(buf, sizeof buf, "ports=%d hubs=%d spokes=%d maxdeg=%d capTests=%d cycles=[%s]", ports, hubs, spokes, maxd, cr.tested, cl.c_str());
            bestInfo = buf;
        }
    }

    int debtCap = 8, Nmax = 60; bool greedy = true; bool apexMode = false; int apexTarget = 4; double noise = 1.5; bool apexConn = false;
    int debt() const { int d = 0; for (int v : active) d += max(0, 3 - deg[v]); return d; }
    void tryFinish() {
        int np = 0;
        for (int v : active) { if (deg[v] < 2) return; if (deg[v] == 2) np++; }
        if (apexMode && deg[0] < apexTarget) return;
        if (ports + np > emax || ports + np < 4) return;
        int save = ports; ports += np;
        finishPiece();
        ports = save;
    }

    void dfs() {
        if (++nodes > nodeCap) return;
        prefixBySize[n]++;
        deepestPrefix = max(deepestPrefix, n);
        tryFinish();
        if (n >= Nmax || n >= MAXN - 3) return;
        int A = active.size();
        // children: neighbour subsets S of active (nonempty, size <= Dmax)
        vector<u64> subs;
        for (u64 m = 1; m < (1ULL << A); m++) if (__builtin_popcountll(m) <= Dmax) subs.push_back(m);
        shuffle(subs.begin(), subs.end(), rng);
        if (greedy) {
            // noisy greedy: favour joining vertices that still need degree, and the apex
            vector<pair<double,u64>> sc;
            uniform_real_distribution<double> U(0.0, noise);
            for (u64 m : subs) {
                double v = 0; int k = 0;
                for (int i = 0; i < A; i++) if ((m >> i) & 1) {
                    int u = active[i]; k++;
                    if (u == 0 && apexMode && deg[0] < apexTarget) v += 2.5;
                    else if (deg[u] < 3) v += 2.0;
                    else v -= 1.0;
                }
                if (k == 1) v -= 1.5;
                sc.push_back({v + U(rng), m});
            }
            sort(sc.begin(), sc.end(), [](const pair<double,u64>& a, const pair<double,u64>& b){ return a.first > b.first; });
            for (size_t i = 0; i < sc.size(); i++) subs[i] = sc[i].second;
        }
        for (u64 sm : subs) {
            if (nodes > nodeCap) return;
            int v = n;
            vector<int> S; for (int i = 0; i < A; i++) if ((sm >> i) & 1) S.push_back(active[i]);
            // degree / hub checks
            bool bad = false;
            for (int u : S) if (deg[u] + 1 > Dmax) bad = true;
            if (bad) continue;
            // apply
            adj[v] = 0; deg[v] = 0;
            for (int u : S) { adj[v] |= 1ULL << u; adj[u] |= 1ULL << v; deg[u]++; deg[v]++; }
            n++;
            bool ok = !hubConflict(v);
            for (int u : S) if (ok && hubConflict(u)) ok = false;
            CycleDP dp = dpStack.back();
            if (ok) {
                ok = dp.introduce(v);
                for (int u : S) if (ok) { u64 c = dp.addEdge(u, v); if (c & DYAD) ok = false; }
            }
            if (ok) {
                int r = forbiddenCoreWith(n, adj, v, coreCap);
                if (r == -1) coreCapHits++;
                if (r != 0) ok = false;
            }
            if (ok) {
                // retire subsets of active+v ; keep <= t active
                vector<int> cand = active; cand.push_back(v);
                int C = cand.size();
                vector<u64> rs;
                for (u64 m = 0; m < (1ULL << C); m++) {
                    int keep = C - __builtin_popcountll(m);
                    if (keep > t) continue;
                    bool fine = true; int np = 0;
                    for (int i = 0; i < C && fine; i++) if ((m >> i) & 1) {
                        int d = deg[cand[i]];
                        if (d < 2) fine = false; else if (d == 2) np++;
                        if (apexMode && cand[i] == 0 && d < apexTarget) fine = false;
                    }
                    if (!fine || ports + np > emax) continue;
                    rs.push_back(m);
                }
                shuffle(rs.begin(), rs.end(), rng);
                if (greedy) {
                    auto score = [&](u64 m) { int sc = 0; for (int i = 0; i < C; i++) if ((m >> i) & 1) sc += (deg[cand[i]] == 2) ? -3 : 1; return sc; };
                    stable_sort(rs.begin(), rs.end(), [&](u64 a, u64 b){ return score(a) > score(b); });
                }
                for (u64 rm : rs) {
                    if (nodes > nodeCap) break;
                    CycleDP dp2 = dp;
                    vector<int> keep; int np = 0;
                    for (int i = 0; i < C; i++) {
                        if ((rm >> i) & 1) { dp2.forget(cand[i]); if (deg[cand[i]] == 2) np++; }
                        else keep.push_back(cand[i]);
                    }
                    if (keep.empty()) continue; // closing is tested by tryFinish at nodes
                    vector<int> saveActive = active; int savePorts = ports;
                    active = keep; ports += np;
                    if (debt() <= debtCap) { dpStack.push_back(dp2); dfs(); dpStack.pop_back(); }
                    active = saveActive; ports = savePorts;
                }
            }
            // undo
            n--;
            for (int u : S) { adj[u] &= ~(1ULL << v); deg[u]--; }
            adj[v] = 0; deg[v] = 0;
        }
    }

    void run() {
        n = 1; adj[0] = 0; deg[0] = 0; active = {0}; ports = 0;
        dpStack.clear(); CycleDP d0; d0.introduce(0); dpStack.push_back(d0);
        dfs();
    }
};

// ---------------------------------------------------------------- self-test
int selftest() {
    mt19937_64 rng(12345);
    int trials = 0;
    // 1. DP spectrum equals brute force on random graphs
    for (int it = 0; it < 400; it++) {
        int n = 5 + rng() % 9;
        u64 A[MAXN] = {0};
        double p = 0.2 + (rng() % 30) / 100.0;
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++)
            if ((rng() % 1000) < p * 1000) { A[i] |= 1ULL << j; A[j] |= 1ULL << i; }
        u64 a = spectrum(n, A), b = bruteSpectrum(n, A);
        if (a == ~0ULL) continue;
        if (a != b) { printf("SELFTEST FAIL spectrum n=%d g6=%s dp=%llx bf=%llx\n", n, toG6(n, A).c_str(), (unsigned long long)a, (unsigned long long)b); return 1; }
        // random order also
        vector<int> o(n); iota(o.begin(), o.end(), 0); shuffle(o.begin(), o.end(), rng);
        u64 c = spectrumOrder(n, A, o);
        if (c != ~0ULL && c != b) { printf("SELFTEST FAIL order\n"); return 1; }
        trials++;
    }
    printf("selftest spectrum: %d random graphs, DP == brute force\n", trials);
    // 2. E bank: dyadic-free, exactly 3 ports, whole graph is an allowed core, no forbidden core
    for (int i = 0; i < 6; i++) {
        SG& g = EBANK[i];
        u64 A[MAXN] = {0}; for (int v = 0; v < g.n; v++) A[v] = g.adj[v];
        u64 sp = spectrum(g.n, A);
        assert(!(sp & DYAD));
        assert(sp == bruteSpectrum(g.n, A));
        int p2 = 0, maxd = 0; for (int v = 0; v < g.n; v++) { int d = __builtin_popcountll(A[v]); if (d == 2) p2++; maxd = max(maxd, d); }
        assert(p2 == 3);
        vector<int> vs(g.n); iota(vs.begin(), vs.end(), 0);
        assert(isE(vs, A));
        int r = anyForbiddenCore(g.n, A, 10000000);
        if (r != 0) { printf("SELFTEST FAIL E member %s has forbidden core\n", EG6[i]); return 1; }
        printf("  E[%d]=%s n=%d maxdeg=%d cycles ok, SM-local ok\n", i, EG6[i], g.n, maxd);
    }
    // 3. controls: K4 (min degree 3) is a forbidden core; C5 (5 ports) is fine;
    //    theta(1,2,2) has two degree-3 and ... check prism (min deg 3, has C4) forbidden core
    {
        u64 A[MAXN] = {0}; int n = 4;
        for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) { A[i] |= 1ULL << j; A[j] |= 1ULL << i; }
        assert(anyForbiddenCore(n, A, 1000000) == 1);
        u64 B[MAXN] = {0};
        for (int i = 0; i < 5; i++) { int j = (i + 1) % 5; B[i] |= 1ULL << j; B[j] |= 1ULL << i; }
        assert(anyForbiddenCore(5, B, 1000000) == 0);
        // two triangles sharing an edge (diamond): 2 ports -> forbidden
        u64 C[MAXN] = {0}; int ed[5][2] = {{0,1},{0,2},{1,2},{1,3},{2,3}};
        for (auto& e : ed) { C[e[0]] |= 1ULL << e[1]; C[e[1]] |= 1ULL << e[0]; }
        assert(anyForbiddenCore(4, C, 1000000) == 1);
        printf("  controls: K4 forbidden, C5 allowed, diamond forbidden\n");
    }
    // 4. cap test control: triangle with a pendant... use C5 + fresh on 3 ports etc.
    {
        // X15 itself: 3 ports. A 4-pole made of two triangles joined by an edge
        u64 A[MAXN] = {0}; int ed[7][2] = {{0,1},{0,4},{1,4},{2,3},{2,5},{3,5},{4,5}};
        for (auto& e : ed) { A[e[0]] |= 1ULL << e[1]; A[e[1]] |= 1ULL << e[0]; }
        CapResult cr = capTests(6, A);
        printf("  cap control (a2-82 child E`ow, order 6, 4 ports): tested=%d failing=%d\n", cr.tested, cr.failing);
        assert(cr.tested > 0);
    }
    // 5. isomorphism under random relabelling of every E graph
    for (int i = 0; i < 6; i++) for (int rep = 0; rep < 20; rep++) {
        SG& g = EBANK[i];
        vector<int> perm(g.n); iota(perm.begin(), perm.end(), 0); shuffle(perm.begin(), perm.end(), rng);
        u64 A[MAXN] = {0};
        for (int a = 0; a < g.n; a++) for (int b = 0; b < g.n; b++) if ((g.adj[a] >> b) & 1) A[perm[a]] |= 1ULL << perm[b];
        vector<int> vs(g.n); iota(vs.begin(), vs.end(), 0);
        assert(isE(vs, A));
        for (int j = 0; j < 6; j++) if (j != i) assert(!isoTo(vs, A, EBANK[j]));
    }
    printf("  isomorphism: all E graphs recognised under 20 random relabellings, pairwise distinct\n");
    // 6. core search equals brute force over all connected induced subsets
    {
        int checked = 0, forb = 0;
        for (int it = 0; it < 600; it++) {
            int n = 4 + rng() % 10;
            u64 A[MAXN] = {0};
            int extra = rng() % 3;
            // sparse random graphs with degrees mostly <= 4
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++)
                if ((int)(rng() % 100) < 25 + 10 * extra) { A[i] |= 1ULL << j; A[j] |= 1ULL << i; }
            if (it % 5 == 0) { // plant an E graph
                SG& g = EBANK[rng() % 6]; if (g.n > n) continue;
                for (int a = 0; a < g.n; a++) A[a] = (A[a] & ~((1ULL << g.n) - 1)) | g.adj[a];
                for (int a = 0; a < g.n; a++) for (int b = g.n; b < n; b++) if ((A[a] >> b) & 1) A[b] |= 1ULL << a; else A[b] &= ~(1ULL << a);
            }
            bool bf = false;
            for (u64 U = 1; U < (1ULL << n) && !bf; U++) {
                int k = __builtin_popcountll(U); if (k < 2) continue;
                // connected?
                int s = __builtin_ctzll(U); u64 seen = 1ULL << s, fr = seen;
                while (fr) { u64 nf = 0; for (u64 m = fr; m; m &= m - 1) nf |= A[__builtin_ctzll(m)]; nf &= U & ~seen; seen |= nf; fr = nf; }
                if (seen != U) continue;
                int low = 0; bool ok = true;
                for (u64 m = U; m; m &= m - 1) { int d = __builtin_popcountll(A[__builtin_ctzll(m)] & U); if (d < 2) ok = false; if (d == 2) low++; }
                if (!ok || low > 3) continue;
                vector<int> vs; for (u64 m = U; m; m &= m - 1) vs.push_back(__builtin_ctzll(m));
                if (low <= 2 || !isE(vs, A)) bf = true;
            }
            bool cs = anyForbiddenCore(n, A, 100000000) == 1;
            if (bf != cs) { printf("SELFTEST FAIL core n=%d g6=%s bf=%d cs=%d\n", n, toG6(n, A).c_str(), bf, cs); return 1; }
            checked++; forb += bf;
        }
        printf("  core search: %d random graphs (%d with a forbidden core) agree with brute force over all subsets\n", checked, forb);
    }
    printf("SELFTEST OK\n");
    return 0;
}

int main(int argc, char** argv) {
    for (int i = 0; i < 6; i++) EBANK.push_back(fromG6(EG6[i]));
    if (argc < 2) { fprintf(stderr, "usage\n"); return 2; }
    string mode = argv[1];
    if (mode == "selftest") return selftest();
    if (mode == "filter") { // H4P census: graph6 on stdin (geng -c -f -d2 ...), args: dmin
        int dmin = argc > 2 ? atoi(argv[2]) : 5;          // < 0: no apex requirement
        bool pairOnly = argc > 3 && string(argv[3]) == "pair"; // a2-82 seed predicates
        int wantPorts = argc > 4 ? atoi(argv[4]) : 4;           // number of degree-2 vertices
        long long in = 0, deg4 = 0, hubok = 0, apexok = 0, dyfree = 0, smok = 0, capok = 0;
        map<int, long long> survByMaxHub;
        char line[512];
        while (fgets(line, sizeof line, stdin)) {
            string g6 = line; while (!g6.empty() && (g6.back() == '\n' || g6.back() == '\r')) g6.pop_back();
            if (g6.empty() || g6[0] == '>') continue;
            in++;
            SG g = fromG6(g6);
            u64 A[MAXN] = {0}; for (int v = 0; v < g.n; v++) A[v] = g.adj[v];
            int p2 = 0; bool bad = false;
            for (int v = 0; v < g.n; v++) { int d = __builtin_popcountll(A[v]); if (d < 2) bad = true; if (d == 2) p2++; }
            if (bad || p2 != wantPorts) continue;
            deg4++;
            bool indep = true;
            for (int v = 0; v < g.n && indep; v++) if (__builtin_popcountll(A[v]) >= 4)
                for (u64 m = A[v]; m; m &= m - 1) if (__builtin_popcountll(A[__builtin_ctzll(m)]) >= 4) { indep = false; break; }
            if (!indep) continue;
            hubok++;
            int bestx = -1, bestd = 0;
            u64 ALL = (g.n == 64) ? ~0ULL : ((1ULL << g.n) - 1);
            for (int x = 0; x < g.n; x++) {
                int d = __builtin_popcountll(A[x]); if (d < dmin) continue;
                u64 rest = ALL & ~(1ULL << x);
                int s0 = __builtin_ctzll(rest); u64 seen = 1ULL << s0, fr = seen;
                while (fr) { u64 nf = 0; for (u64 m = fr; m; m &= m - 1) nf |= A[__builtin_ctzll(m)]; nf &= rest & ~seen; seen |= nf; fr = nf; }
                if (seen == rest && d > bestd) { bestd = d; bestx = x; }
            }
            if (dmin < 0) { bestd = 0; for (int x = 0; x < g.n; x++) bestd = max(bestd, (int)__builtin_popcountll(A[x])); }
            else if (bestx < 0) continue;
            apexok++;
            u64 sp = spectrum(g.n, A);
            if (sp & DYAD) continue;
            dyfree++;
            if (anyForbiddenCore(g.n, A, 200000000) != 0) continue;
            smok++;
            CapResult cr = capTests(g.n, A, pairOnly);
            if (cr.failing) continue;
            capok++;
            survByMaxHub[bestd]++;
            printf("SURVIVOR %s n=%d apexdeg=%d\n", g6.c_str(), g.n, bestd);
        }
        printf("FILTER pairOnly=%d ports=%d", (int)pairOnly, wantPorts);
        printf(" dmin=%d in=%lld exactPorts=%lld hubsIndep=%lld apexConnected=%lld dyadicFree=%lld SMlocal=%lld capPass=%lld\n",
               dmin, in, deg4, hubok, apexok, dyfree, smok, capok);
        printf("  survivors by apex (or max) degree:"); for (auto& kv : survByMaxHub) printf(" %d:%lld", kv.first, kv.second); printf("\n");
        return 0;
    }
    if (mode == "check") { // check g6 ... : spectrum, SM-local cores, cap tests
        for (int a = 2; a < argc; a++) {
            SG g = fromG6(argv[a]);
            u64 A[MAXN] = {0}; for (int v = 0; v < g.n; v++) A[v] = g.adj[v];
            u64 sp = spectrum(g.n, A);
            string cl; for (int L = 3; L < 64; L++) if ((sp >> L) & 1) cl += to_string(L) + " ";
            int ports = 0, maxd = 0; for (int v = 0; v < g.n; v++) { int d = __builtin_popcountll(A[v]); if (d == 2) ports++; maxd = max(maxd, d); }
            int core = anyForbiddenCore(g.n, A, 200000000);
            CapResult cr = capTests(g.n, A);
            printf("CHECK %s n=%d ports=%d maxdeg=%d dyadic=%s cycles=[%s] forbiddenCore=%d capTested=%d capFailing=%d\n",
                   argv[a], g.n, ports, maxd, (sp & DYAD) ? "YES" : "no", cl.c_str(), core, cr.tested, cr.failing);
        }
        return 0;
    }
    if (mode == "search") {
        if (argc < 9) { fprintf(stderr, "search t emax Dmax hubmin seed nodes restarts [spokeFrac]\n"); return 2; }
        int t = atoi(argv[2]), emax = atoi(argv[3]), Dmax = atoi(argv[4]), hubmin = atoi(argv[5]);
        unsigned long long seed = strtoull(argv[6], 0, 10);
        long long nodes = atoll(argv[7]); int restarts = atoi(argv[8]);
        double sf = argc > 9 ? atof(argv[9]) : 0.0;
        int debtCap = argc > 10 ? atoi(argv[10]) : 2 * t;
        int Nmax = argc > 11 ? atoi(argv[11]) : 60;
        int apexTarget = argc > 12 ? atoi(argv[12]) : 0;   // 0: no apex mode
        double noise = argc > 13 ? atof(argv[13]) : 1.5;
        int apexConn = argc > 14 ? atoi(argv[14]) : 0;     // 1: require piece - apex connected
        int globalBest = 0; string gb6, ginfo; int gDeep = 0; map<int, long long> fin; long long capRej = 0, coreCap = 0;
        for (int r = 0; r < restarts; r++) {
            Search S; S.t = t; S.emax = emax; S.Dmax = Dmax; S.hubmin = hubmin; S.spokeFrac = sf;
            S.nodeCap = nodes; S.rng.seed(seed * 1000003ULL + r);
            S.debtCap = debtCap; S.Nmax = Nmax; S.noise = noise;
            if (apexTarget > 0) { S.apexMode = true; S.apexTarget = apexTarget; }
            S.apexConn = apexConn != 0;
            S.run();
            for (auto& kv : S.finishedBySize) fin[kv.first] += kv.second;
            capRej += S.capRejects; coreCap += S.coreCapHits;
            gDeep = max(gDeep, S.deepestPrefix);
            if (S.bestN > globalBest) { globalBest = S.bestN; gb6 = S.bestG6; ginfo = S.bestInfo; }
            printf("restart %d seed %llu: best finished n=%d deepest prefix=%d nodes=%lld\n", r, seed, S.bestN, S.deepestPrefix, S.nodes);
            fflush(stdout);
        }
        printf("RESULT t=%d emax=%d Dmax=%d hubmin=%d spokeFrac=%.2f debtCap=%d Nmax=%d apexTarget=%d noise=%.2f apexConn=%d seed=%llu nodes/restart=%lld restarts=%d\n", t, emax, Dmax, hubmin, sf, debtCap, Nmax, apexTarget, noise, apexConn, seed, nodes, restarts);
        printf("  best finished piece n=%d g6=%s %s\n", globalBest, gb6.c_str(), ginfo.c_str());
        printf("  deepest live prefix=%d capRejects=%lld coreCapHits=%lld\n", gDeep, capRej, coreCap);
        printf("  closable candidates by size (cap tests run only on record sizes):"); for (auto& kv : fin) printf(" %d:%lld", kv.first, kv.second); printf("\n");
        if (globalBest > 0) {
            // independent re-verification of the best piece
            SG g = fromG6(gb6);
            u64 A[MAXN] = {0}; for (int v = 0; v < g.n; v++) A[v] = g.adj[v];
            u64 sp = spectrum(g.n, A);
            assert(!(sp & DYAD));
            if (g.n <= 26) assert(sp == bruteSpectrum(g.n, A));
            assert(anyForbiddenCore(g.n, A, 50000000) == 0);
            CapResult cr = capTests(g.n, A);
            assert(cr.failing == 0);
            printf("  re-verified: dyadic-free, SM-local, cap tests (%d) pass%s\n", cr.tested, g.n <= 26 ? ", spectrum == brute force" : "");
        }
        return 0;
    }
    return 2;
}
