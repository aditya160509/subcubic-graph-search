#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using namespace std;

int W, D, LMAX;
long long NODECAP;
const int MAXC = 80;
int third[4][MAXC];
vector<int> adj[400];
int nv;
int apex = 0;
long long nodes = 0;
int maxDepth = 0;
long long reachedCount[MAXC];
bool capped = false;
bool vis[400];
int startv;
bool found;

int vid(int r, int c) {
    return 1 + c * W + r;
}

void addEdge(int a, int b) {
    adj[a].push_back(b);
    adj[b].push_back(a);
}

void removeEdge(int a, int b) {
    for (int i = 0; i < (int)adj[a].size(); i++) if (adj[a][i] == b) { adj[a].erase(adj[a].begin() + i); break; }
    for (int i = 0; i < (int)adj[b].size(); i++) if (adj[b][i] == a) { adj[b].erase(adj[b].begin() + i); break; }
}

void cdfs(int v, int depth, int target) {
    if (found) return;
    for (int i = 0; i < (int)adj[v].size(); i++) {
        int u = adj[v][i];
        if (u == startv) {
            if (depth + 1 == target) { found = true; return; }
        } else if (!vis[u] && depth + 1 < target) {
            vis[u] = true;
            cdfs(u, depth + 1, target);
            vis[u] = false;
            if (found) return;
        }
    }
}

bool dyadicThrough(int v) {
    int lens[3] = {4, 8, 16};
    for (int li = 0; li < 3; li++) {
        found = false;
        startv = v;
        memset(vis, 0, sizeof vis);
        vis[v] = true;
        cdfs(v, 0, lens[li]);
        if (found) return true;
    }
    return false;
}

void rec(int c, int r);

void nextVertex(int c, int r) {
    if (r + 1 < W) rec(c, r + 1);
    else {
        if (c + 1 > maxDepth) maxDepth = c + 1;
        reachedCount[c + 1]++;
        if (c + 1 >= LMAX) {
            if (getenv("DUMP")) {
                printf("STRIP");
                for (int cc = 0; cc < LMAX; cc++)
                    for (int rr = 0; rr < W; rr++) {
                        int x = third[rr][cc];
                        int tc = -1, tr = -1;
                        if (x >= 1000) { tc = (x - 1000 - 1) / W; tr = (x - 1000 - 1) % W; }
                        printf(" %d,%d:%d:%d,%d", rr, cc, x < 1000 ? x : 1, tr, tc);
                    }
                printf("\n");
                fflush(stdout);
                exit(0);
            }
            return;
        }
        rec(c + 1, 0);
    }
}

int SPLITC = -1, NW = 1, WID = 0; long long splitK = 0;
// parallel split: worker WID of NW takes every NW-th subtree at column SPLITC (prefix is redone by all workers)
void rec(int c, int r) {
    if (c == SPLITC && r == 0 && (splitK++ % NW) != WID) return;
    if (capped) return;
    nodes++;
    if (nodes > NODECAP) { capped = true; return; }
    int v = vid(r, c);
    if (r == 0) {
        for (int rr = 0; rr < W; rr++) {
            int u = vid(rr, c);
            adj[u].clear();
        }
        for (int rr = 0; rr < W; rr++) {
            if (c > 0) addEdge(vid(rr, c - 1), vid(rr, c));
        }
        for (int rr = 0; rr < W; rr++) {
            for (int cc = c - D; cc < c; cc++) {
                if (cc < 0) continue;
                for (int r2 = 0; r2 < W; r2++) {
                    int x = third[r2][cc];
                    if (x >= 1000 && x - 1000 == vid(rr, c)) addEdge(vid(r2, cc), vid(rr, c));
                }
            }
        }
        if (c > 0) {
            for (int rr = 0; rr < W; rr++) {
                if (dyadicThrough(vid(rr, c))) {
                    for (int k = 0; k < W; k++) {
                        int u = vid(k, c);
                        while (!adj[u].empty()) removeEdge(u, adj[u][0]);
                    }
                    return;
                }
            }
        }
    }
    bool matched = false;
    for (int cc = c - D; cc <= c; cc++) {
        if (cc < 0) continue;
        for (int r2 = 0; r2 < W; r2++) {
            if (cc == c && r2 >= r) continue;
            if (third[r2][cc] == 1000 + v) matched = true;
        }
    }
    if (matched) {
        third[r][c] = -2;
        nextVertex(c, r);
    } else {
        third[r][c] = -1;
        addEdge(v, apex);
        if (!dyadicThrough(v)) nextVertex(c, r);
        removeEdge(v, apex);
        if (c < D) {
            third[r][c] = -3;
            nextVertex(c, r);
        }
        for (int cc = c; cc <= c + D && cc < LMAX; cc++) {
            for (int r2 = 0; r2 < W; r2++) {
                if (cc == c && r2 <= r) continue;
                if (r2 == r && cc == c) continue;
                if (r2 == r && cc == c + 1) continue;
                int u = vid(r2, cc);
                bool taken = false;
                for (int c3 = cc - D; c3 <= c; c3++) {
                    if (c3 < 0) continue;
                    for (int r3 = 0; r3 < W; r3++) {
                        if (c3 == c && r3 >= r) continue;
                        if (third[r3][c3] == 1000 + u) taken = true;
                    }
                }
                if (taken) continue;
                if (cc == c && r2 < r) continue;
                third[r][c] = 1000 + u;
                if (cc == c) {
                    addEdge(v, u);
                    bool bad = dyadicThrough(v);
                    if (!bad) nextVertex(c, r);
                    removeEdge(v, u);
                } else {
                    nextVertex(c, r);
                }
            }
        }
    }
    third[r][c] = 0;
    if (r == 0) {
        for (int k = 0; k < W; k++) {
            int u = vid(k, c);
            while (!adj[u].empty()) removeEdge(u, adj[u][0]);
        }
    }
}

int main(int argc, char **argv) {
    W = atoi(argv[1]);
    D = atoi(argv[2]);
    LMAX = atoi(argv[3]);
    NODECAP = atoll(argv[4]);
    if (argc > 7) { SPLITC = atoi(argv[5]); NW = atoi(argv[6]); WID = atoi(argv[7]); }
    memset(third, 0, sizeof third);
    rec(0, 0);
    printf("W=%d D=%d: nodes %lld%s, deepest surviving window %d columns (cap %d)\n", W, D, nodes, capped ? " (NODE CAP HIT)" : "", maxDepth, LMAX);
    printf("  partial strips surviving to length L:");
    for (int c = 1; c <= maxDepth; c++) printf(" %d:%lld", c, reachedCount[c]);
    printf("\n");
    return 0;
}
