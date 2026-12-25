// Complete enumerator for connected simple triangle-free subcubic graphs with
// min degree 2, exactly D vertices of degree 2, order n <= N, and no cycle of
// length 4, 8, 16, or 32.
//
// Usage: plain_side_fast D N seconds [mod res depthN] [--filt] [--all] [--no-sym] [--no-c16] [--no-c32]
// Exit status: 0 = COMPLETE, 2 = TIMEOUT.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <cstdint>
#include <algorithm>

typedef uint64_t U;

int D, N, n, marks, ecur;
int adj[64][3], dg[64], cap_[64];
U adjm[64];
int ds[64];
long nodes = 0, cnt[64], filt_cnt[64], seen = 0;
long mod_v = 1, res_v = 0, depthN = 0;
double lim = 60.0;
bool timed_out = false;
bool filt_mode = false;
bool all_found = false;
bool check_c16 = true;
bool check_c32 = true;
bool use_sym = true;

static inline bool has_path_7(int a, int b) {
    int ea[32]; U ma[32]; int na = 0;
    for (int i1 = 0; i1 < dg[a]; i1++) {
        int v1 = adj[a][i1]; if (v1 == b) continue;
        U m1 = (1ull << v1);
        for (int i2 = 0; i2 < dg[v1]; i2++) {
            int v2 = adj[v1][i2]; if (v2 == a || v2 == b) continue;
            U m2 = m1 | (1ull << v2);
            for (int i3 = 0; i3 < dg[v2]; i3++) {
                int v3 = adj[v2][i3]; if (v3 == a || v3 == b || (m1 >> v3 & 1)) continue;
                ea[na] = v3;
                ma[na] = m2;
                na++;
            }
        }
    }
    if (na == 0) return false;
    U end_a = 0;
    for (int k = 0; k < na; k++) end_a |= (1ull << ea[k]);

    for (int j1 = 0; j1 < dg[b]; j1++) {
        int w1 = adj[b][j1]; if (w1 == a) continue;
        U m1 = (1ull << w1);
        for (int j2 = 0; j2 < dg[w1]; j2++) {
            int w2 = adj[w1][j2]; if (w2 == a || w2 == b) continue;
            U m2 = m1 | (1ull << w2);
            for (int j3 = 0; j3 < dg[w2]; j3++) {
                int w3 = adj[w2][j3]; if (w3 == a || w3 == b || (m1 >> w3 & 1)) continue;
                U m3 = m2 | (1ull << w3);
                U nexts = adjm[w3] & end_a & ~m3;
                while (nexts) {
                    int w4 = __builtin_ctzll(nexts);
                    nexts &= nexts - 1;
                    for (int k = 0; k < na; k++) {
                        if (ea[k] == w4 && !(ma[k] & m3)) return true;
                    }
                }
            }
        }
    }
    return false;
}

static inline void bfs_dist(int src) {
    for (int i = 0; i < n; i++) ds[i] = 99;
    int q[64], h = 0, t = 0;
    q[t++] = src; ds[src] = 0;
    U vis = 1ull << src;
    while (h < t) {
        int x = q[h++];
        int nd = ds[x] + 1;
        U nb = adjm[x] & ~vis;
        while (nb) {
            int y = __builtin_ctzll(nb);
            nb &= nb - 1;
            vis |= 1ull << y;
            ds[y] = nd;
            q[t++] = y;
        }
    }
}

static bool has_path_exact(int x, int t, int l, U used) {
    if (l == 1) return (adjm[x] >> t) & 1;
    if (ds[x] > l) return false;
    U nb = adjm[x] & ~used & ~(1ull << t);
    while (nb) {
        int y = __builtin_ctzll(nb);
        nb &= nb - 1;
        if (ds[y] <= l - 1) {
            if (has_path_exact(y, t, l - 1, used | (1ull << y))) return true;
        }
    }
    return false;
}

static inline bool edge_ok(int a, int b) {
    if (adjm[a] & adjm[b]) return false;
    U n2 = 0;
    for (int k = 0; k < dg[a]; k++) n2 |= adjm[adj[a][k]];
    if (n2 & adjm[b]) return false;
    if (n >= 8 && ecur >= 7) {
        if (has_path_7(a, b)) return false;
    }
    if ((check_c16 && n >= 16 && ecur >= 15) || (check_c32 && n >= 32 && ecur >= 31)) {
        bfs_dist(b);
        if (check_c16 && n >= 16 && ecur >= 15 && ds[a] <= 15) {
            if (has_path_exact(a, b, 15, (1ull << a) | (1ull << b))) return false;
        }
        if (check_c32 && n >= 32 && ecur >= 31 && ds[a] <= 31) {
            if (has_path_exact(a, b, 31, (1ull << a) | (1ull << b))) return false;
        }
    }
    return true;
}

static inline void add_e(int a, int b) {
    adj[a][dg[a]++] = b; adj[b][dg[b]++] = a;
    adjm[a] |= (1ull << b); adjm[b] |= (1ull << a);
    ecur++;
}
static inline void del_e(int a, int b) {
    dg[a]--; dg[b]--;
    adjm[a] &= ~(1ull << b); adjm[b] &= ~(1ull << a);
    ecur--;
}

static bool is_biconnected() {
    int disc[64], low[64], timer = 0;
    memset(disc, -1, n * sizeof(int));
    bool bad = false;
    auto dfs = [&](auto& self, int u, int p) -> void {
        disc[u] = low[u] = timer++;
        int children = 0;
        for (int i = 0; i < dg[u]; i++) {
            int v = adj[u][i];
            if (v == p) continue;
            if (disc[v] == -1) {
                children++;
                self(self, v, u);
                low[u] = std::min(low[u], low[v]);
                if (p != -1 && low[v] >= disc[u]) bad = true;
            } else {
                low[u] = std::min(low[u], disc[v]);
            }
        }
        if (p == -1 && children > 1) bad = true;
    };
    dfs(dfs, 0, -1);
    return !bad && timer == n;
}

static void collect_paths(int u, int t, int len, U used, U& mask) {
    if (u == t) {
        if (len < 64) mask |= (1ull << len);
        return;
    }
    if (len >= 22) return;
    U nb = adjm[u] & ~used;
    while (nb) {
        int v = __builtin_ctzll(nb);
        nb &= nb - 1;
        collect_paths(v, t, len + 1, used | (1ull << v), mask);
    }
}

static bool passes_filter() {
    if (!is_biconnected()) return false;
    int d2[8], nd2 = 0;
    for (int i = 0; i < n; i++) if (dg[i] == 2) d2[nd2++] = i;
    if (nd2 != D) return false;
    for (int a = 0; a < nd2; a++) {
        for (int b = a + 1; b < nd2; b++) {
            int u = d2[a], v = d2[b];
            if ((adjm[u] >> v) & 1) continue;
            U m = 0;
            collect_paths(u, v, 0, 1ull << u, m);
            U iv36 = ((1ull << 7) - 1) ^ ((1ull << 3) - 1);
            U iv514 = ((1ull << 15) - 1) ^ ((1ull << 5) - 1);
            U iv821 = ((1ull << 22) - 1) ^ ((1ull << 8) - 1);
            if ((m & iv36) == iv36) continue;
            if (n >= 29 && (m & iv514) == iv514) continue;
            if (n >= 29 && (m & iv821) == iv821) continue;
            return true;
        }
    }
    return false;
}

static void print_graph() {
    printf("FOUND n=%d:", n);
    for (int a = 0; a < n; a++)
        for (int k = 0; k < dg[a]; k++)
            if (adj[a][k] > a) printf(" %d-%d", a, adj[a][k]);
    puts("");
}

void go(int i, int from, bool sharded) {
    if (timed_out) return;
    if (!(++nodes & 4095) && (double)clock() > lim * CLOCKS_PER_SEC) { timed_out = true; return; }

    while (i < n && dg[i] == cap_[i]) { i++; from = i + 1; }
    if (i == n) {
        if (marks == D) {
            cnt[n]++;
            if (filt_mode) {
                if (passes_filter()) {
                    filt_cnt[n]++;
                    print_graph();
                }
            } else if (all_found || cnt[n] <= 5) {
                print_graph();
            }
        }
        return;
    }

    if (n == N) {
        int rem_m = D - marks;
        int can_m = 0, open_slots = 0;
        for (int x = i; x < n; x++) {
            if (cap_[x] == 3) {
                open_slots += 3 - dg[x];
                if (dg[x] <= 2) can_m++;
            }
        }
        if (can_m < rem_m || open_slots < rem_m || ((open_slots - rem_m) & 1)) return;
    }

    if (depthN && !sharded && n == depthN) {
        if (seen++ % mod_v != res_v) return;
        sharded = true;
    }

    if (from < i + 1) from = i + 1;

    int tried_dg[32], tried_cap[32], nt = 0;
    U tried_adj[32];
    for (int j = from; j < n; j++) {
        if (dg[j] >= cap_[j]) continue;
        if (use_sym) {
            bool is_twin = false;
            for (int t = 0; t < nt; t++) {
                if (tried_dg[t] == dg[j] && tried_cap[t] == cap_[j] && tried_adj[t] == adjm[j]) {
                    is_twin = true; break;
                }
            }
            if (is_twin) continue;
            if (nt < 32) {
                tried_dg[nt] = dg[j]; tried_cap[nt] = cap_[j]; tried_adj[nt] = adjm[j]; nt++;
            }
        }
        if (edge_ok(i, j)) {
            add_e(i, j);
            go(i, j + 1, sharded);
            del_e(i, j);
            if (timed_out) return;
        }
    }

    if (n < N) {
        int j = n++;
        dg[j] = 0; cap_[j] = 3; adjm[j] = 0;
        add_e(i, j);
        go(i, n, sharded);
        del_e(i, j);
        n--;
        if (timed_out) return;
    }

    if (cap_[i] == 3 && dg[i] == 2 && marks < D) {
        cap_[i] = 2; marks++;
        go(i + 1, i + 2, sharded);
        marks--; cap_[i] = 3;
    }
}

int main(int argc, char** argv) {
    if (argc < 4) {
        fprintf(stderr, "Usage: %s D N seconds [mod res depthN] [--filt] [--all] [--no-sym] [--no-c16] [--no-c32]\n", argv[0]);
        return 1;
    }
    D = atoi(argv[1]);
    N = atoi(argv[2]);
    lim = atof(argv[3]);
    int pos = 4;
    if (pos + 2 < argc && argv[pos][0] != '-') {
        mod_v = atol(argv[pos]);
        res_v = atol(argv[pos + 1]);
        depthN = atol(argv[pos + 2]);
        pos += 3;
    }
    for (int k = pos; k < argc; k++) {
        if (!strcmp(argv[k], "--filt")) filt_mode = true;
        else if (!strcmp(argv[k], "--all")) all_found = true;
        else if (!strcmp(argv[k], "--no-sym")) use_sym = false;
        else if (!strcmp(argv[k], "--no-c16")) check_c16 = false;
        else if (!strcmp(argv[k], "--no-c32")) check_c32 = false;
    }
    memset(adjm, 0, sizeof(adjm));
    memset(dg, 0, sizeof(dg));
    n = 1; cap_[0] = 2; marks = 1; ecur = 0;
    go(0, 1, false);
    printf("D=%d N=%d %s nodes=%ld time=%.2f parts=%ld mod=%ld res=%ld depth=%ld graphs:",
           D, N, timed_out ? "TIMEOUT" : "COMPLETE", nodes, (double)clock() / CLOCKS_PER_SEC, seen, mod_v, res_v, depthN);
    for (int i = 0; i <= N; i++) if (cnt[i]) printf(" n%d:%ld", i, cnt[i]);
    if (filt_mode) {
        printf(" | filt:");
        for (int i = 0; i <= N; i++) if (filt_cnt[i]) printf(" n%d:%ld", i, filt_cnt[i]);
    }
    puts("");
    fflush(stdout);
    return timed_out ? 2 : 0;
}
