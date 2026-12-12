// (ADJ) adversary, structured family: mod-3 gadget blow-ups.
// Reads graph6 (last token of each line). Keeps graphs with max deg 3, min deg >= 2, and no cycle of
// length 4, 8, 16, 32 (all powers of 2 <= n, n <= 63). For such a "gadget" X it looks for ports:
//   2-port: deg-2 vertices p,q such that every simple p-q path has the same length mod 3 (r);
//   3-port: deg-2 vertices a,b,c with every pair consistent mod 3.
// Construction (see status/CASE_C_TSTAR_ADJ_ADVERSARY.md): H = bipartite cubic graph, every vertex of H
// replaced by a 3-port gadget (or every edge of H by a 2-port gadget), H-edges subdivided so that every
// cycle not inside one gadget has length = 0 mod 3. Then G is dyadic-free iff X is, tw(G) >= tw(H).
// Prints, per input graph, the best construction fraction (#deg-2 / #vertices) it yields.
// usage: gadget_scan < file.g6     output: "BEST3 frac n d ports g6" / "BEST2 ..." lines + summary.
#include <cstdio>
#include <cstring>
#include <string>
#include <vector>
#include <algorithm>
using namespace std;
static int n, deg[64], adj[64][3];
static bool parse(const char* s) {
    n = s[0] - 63; if (n < 1 || n > 62) return false;
    memset(deg, 0, sizeof deg);
    int k = 6, idx = 1, val = 0;
    for (int j = 1; j < n; j++) for (int i = 0; i < j; i++) {
        if (k == 6) { val = s[idx++] - 63; k = 0; }
        if ((val >> (5 - k)) & 1) { if (deg[i] == 3 || deg[j] == 3) return false; adj[i][deg[i]++] = j; adj[j][deg[j]++] = i; }
        k++;
    }
    return true;
}
// exact-length cycle search with BFS-distance pruning, early exit
static int s0, L, onp[64], dist0[64]; static bool found;
static void dfsL(int v, int len) {
    for (int i = 0; i < deg[v] && !found; i++) { int w = adj[v][i];
        if (w == s0) { if (len + 1 == L && len >= 2) found = true; continue; }
        if (w < s0 || onp[w] || len + 1 + dist0[w] > L) continue;
        onp[w] = 1; dfsL(w, len + 1); onp[w] = 0; }
}
static bool hasCycle(int LL) {
    L = LL; found = false;
    for (s0 = 0; s0 < n && !found; s0++) {
        // BFS distances from s0 within vertices >= s0
        int q[64], h = 0, t = 0; for (int i = 0; i < n; i++) dist0[i] = 1000; dist0[s0] = 0; q[t++] = s0;
        while (h < t) { int v = q[h++]; for (int i = 0; i < deg[v]; i++) { int w = adj[v][i]; if (w >= s0 && dist0[w] > dist0[v] + 1) { dist0[w] = dist0[v] + 1; q[t++] = w; } } }
        memset(onp, 0, sizeof onp); onp[s0] = 1; dfsL(s0, 0);
    }
    return found;
}
// residue mask (mod 3) of all simple p-q paths; stops once two residues are seen
static int tgt, mask;
static void dfsP(int v, int len) {
    if (mask & (mask - 1)) return;
    for (int i = 0; i < deg[v]; i++) { int w = adj[v][i];
        if (w == tgt) { mask |= 1 << ((len + 1) % 3); if (mask & (mask - 1)) return; continue; }
        if (onp[w]) continue; onp[w] = 1; dfsP(w, len + 1); onp[w] = 0; if (mask & (mask - 1)) return; }
}
static int pathMask(int p, int q) { memset(onp, 0, sizeof onp); onp[p] = 1; tgt = q; mask = 0; dfsP(p, 0); return mask; }
static int res(int m) { return m == 1 ? 0 : m == 2 ? 1 : m == 4 ? 2 : -1; }
static int subd(int x) { int l = (((-x) % 3) + 3) % 3; if (l == 0) l = 3; return l - 1; } // H-edge of length l = -x mod 3, l in {1,2,3}: l-1 new deg-2 vertices
int main() {
    char buf[4096]; long tot = 0, ok = 0; double best3 = 9, best2 = 9;
    while (fgets(buf, sizeof buf, stdin)) {
        char* tok = nullptr; for (char* p = strtok(buf, " \t\r\n"); p; p = strtok(nullptr, " \t\r\n")) tok = p;
        if (!tok || !parse(tok)) continue; tot++;
        vector<int> D; bool bad = false;
        for (int i = 0; i < n; i++) { if (deg[i] < 2) bad = true; if (deg[i] == 2) D.push_back(i); }
        if (bad) continue;
        for (int LL = 4; LL <= n && !bad; LL *= 2) if (hasCycle(LL)) bad = true;
        if (bad) continue; ok++;
        int d = D.size(), m = d;
        vector<vector<int>> R(m, vector<int>(m, -1));
        for (int i = 0; i < m; i++) for (int j = i + 1; j < m; j++) R[i][j] = R[j][i] = res(pathMask(D[i], D[j]));
        double g2 = 9, g3 = 9; int b2[2] = {-1, -1}, b3[3] = {-1, -1, -1};
        for (int i = 0; i < m; i++) for (int j = i + 1; j < m; j++) if (R[i][j] >= 0) {
            int s = (((-(2 + R[i][j])) % 3) + 3) % 3; /* u-p edge + p..q path + q-v edge, s extra subdivisions */ double f = 1.5 * (d - 2 + s) / (1 + 1.5 * (n + s));
            if (f < g2) { g2 = f; b2[0] = D[i]; b2[1] = D[j]; } }
        for (int i = 0; i < m; i++) for (int j = i + 1; j < m; j++) for (int k = j + 1; k < m; k++) {
            int tab = R[i][j], tbc = R[j][k], tac = R[i][k]; if (tab < 0 || tbc < 0 || tac < 0) continue;
            int x[3]; x[0] = ((tab + tac - tbc) * 2) % 3; x[1] = ((tab + tbc - tac) * 2) % 3; x[2] = ((tac + tbc - tab) * 2) % 3; // 2 = 1/2 mod 3
            for (int& y : x) y = ((y % 3) + 3) % 3;
            int perm[3] = {0, 1, 2}; int bestS = 99;
            do { int S = 0; for (int a = 0; a < 3; a++) S += subd(x[a] + x[perm[a]]); bestS = min(bestS, S); } while (next_permutation(perm, perm + 3));
            double S = bestS / 2.0, f = (d - 3 + S) / (n + S);
            if (f < g3) { g3 = f; b3[0] = D[i]; b3[1] = D[j]; b3[2] = D[k]; } }
        if (g3 < 9) printf("GAD3 %.4f n=%d d=%d ports=%d,%d,%d %s\n", g3, n, d, b3[0], b3[1], b3[2], tok);
        if (g2 < 9) printf("GAD2 %.4f n=%d d=%d ports=%d,%d %s\n", g2, n, d, b2[0], b2[1], tok);
        best3 = min(best3, g3); best2 = min(best2, g2);
    }
    fprintf(stderr, "SUMMARY graphs=%ld dyadic_free=%ld best3=%.4f best2=%.4f\n", tot, ok, best3, best2);
}
