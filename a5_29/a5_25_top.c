#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 64

int n;
int deg[MAXN];
int adj[MAXN][MAXN];
int used[MAXN];
int target;
int ty;
long long nodes;
long long nodelimit;
int aborted;

int stackq[MAXN];
int distb[MAXN];

int reach_count(int from)
{
    int seen[MAXN];
    int head = 0;
    int tail = 0;
    int i;
    int found = 0;
    for (i = 0; i < n; i++) {
        seen[i] = 0;
    }
    seen[from] = 1;
    stackq[tail] = from;
    tail++;
    while (head < tail) {
        int v = stackq[head];
        int k;
        head++;
        for (k = 0; k < deg[v]; k++) {
            int w = adj[v][k];
            if (seen[w] || (used[w] && w != ty)) {
                continue;
            }
            seen[w] = 1;
            if (w == ty) {
                found = 1;
                continue;
            }
            stackq[tail] = w;
            tail++;
        }
    }
    if (!found) {
        return -1;
    }
    return tail;
}

int dist_to_y(int from)
{
    int head = 0;
    int tail = 0;
    int i;
    for (i = 0; i < n; i++) {
        distb[i] = -1;
    }
    distb[from] = 0;
    stackq[tail] = from;
    tail++;
    while (head < tail) {
        int v = stackq[head];
        int k;
        head++;
        for (k = 0; k < deg[v]; k++) {
            int w = adj[v][k];
            if (distb[w] >= 0) {
                continue;
            }
            if (w == ty) {
                return distb[v] + 1;
            }
            if (used[w]) {
                continue;
            }
            distb[w] = distb[v] + 1;
            stackq[tail] = w;
            tail++;
        }
    }
    return -1;
}

int search(int v, int len)
{
    int k;
    int need;
    int r;
    int d;
    nodes++;
    if (nodelimit > 0 && nodes > nodelimit) {
        aborted = 1;
        return 0;
    }
    if (v == ty) {
        if (len == target) {
            return 1;
        }
        return 0;
    }
    need = target - len;
    d = dist_to_y(v);
    if (d < 0 || d > need) {
        return 0;
    }
    r = reach_count(v);
    if (r < 0 || r < need) {
        return 0;
    }
    for (k = 0; k < deg[v]; k++) {
        int w = adj[v][k];
        if (used[w]) {
            continue;
        }
        used[w] = 1;
        if (search(w, len + 1)) {
            used[w] = 0;
            return 1;
        }
        used[w] = 0;
        if (aborted) {
            return 0;
        }
    }
    return 0;
}

int has_path(int x, int y, int L)
{
    int i;
    for (i = 0; i < n; i++) {
        used[i] = 0;
    }
    used[x] = 1;
    target = L;
    ty = y;
    return search(x, 0);
}

int parse_g6(char *s)
{
    int i;
    int j;
    int k = 0;
    int bit = 0;
    int val = 0;
    char *p = s;
    n = p[0] - 63;
    p++;
    for (i = 0; i < n; i++) {
        deg[i] = 0;
    }
    for (j = 1; j < n; j++) {
        for (i = 0; i < j; i++) {
            if (bit == 0) {
                val = p[k] - 63;
                k++;
                bit = 6;
            }
            bit--;
            if ((val >> bit) & 1) {
                adj[i][deg[i]] = j;
                deg[i]++;
                adj[j][deg[j]] = i;
                deg[j]++;
            }
        }
    }
    return n;
}

int top_gap(int x, int y, int *p1out)
{
    int L;
    int p1 = -1;
    for (L = n - 1; L >= 1; L--) {
        if (has_path(x, y, L)) {
            p1 = L;
            break;
        }
        if (aborted) {
            return -2;
        }
    }
    *p1out = p1;
    if (p1 < 0) {
        return -1;
    }
    for (L = p1 - 1; L >= 1; L--) {
        if (has_path(x, y, L)) {
            return p1 - L;
        }
        if (aborted) {
            return -2;
        }
    }
    return 99;
}

int selftest(void)
{
    char k4[] = "C~";
    int p1;
    int g;
    parse_g6(k4);
    g = top_gap(0, 1, &p1);
    if (p1 != 3 || g != 1) {
        return 0;
    }
    return 1;
}

int main(int argc, char **argv)
{
    char line[4096];
    int mode = 0;
    long long cases = 0;
    long long fails = 0;
    long long aborts = 0;
    long long hist[8];
    int i;
    nodelimit = 0;
    if (argc > 1) {
        mode = atoi(argv[1]);
    }
    if (argc > 2) {
        nodelimit = atoll(argv[2]);
    }
    for (i = 0; i < 8; i++) {
        hist[i] = 0;
    }
    if (!selftest()) {
        printf("SELFTEST FAILED\n");
        return 1;
    }
    while (fgets(line, sizeof(line), stdin)) {
        int x;
        int y;
        char *tok;
        int len = strlen(line);
        while (len > 0 && (line[len - 1] == '\n' || line[len - 1] == '\r')) {
            line[len - 1] = 0;
            len--;
        }
        if (len == 0) {
            continue;
        }
        tok = strtok(line, " ");
        parse_g6(tok);
        if (mode == 0) {
            for (x = 0; x < n; x++) {
                for (y = x + 1; y < n; y++) {
                    int p1;
                    int g;
                    int ok = 1;
                    for (i = 0; i < n; i++) {
                        if (i != x && i != y && deg[i] < 3) {
                            ok = 0;
                        }
                    }
                    if (!ok) {
                        continue;
                    }
                    aborted = 0;
                    nodes = 0;
                    g = top_gap(x, y, &p1);
                    if (g == -2) {
                        aborts++;
                        continue;
                    }
                    cases++;
                    if (g >= 0 && g < 7) {
                        hist[g]++;
                    }
                    if (g >= 3) {
                        fails++;
                        printf("FAIL %s x=%d y=%d p1=%d gap=%d\n", tok, x, y, p1, g);
                    }
                }
            }
        } else {
            char *a = strtok(NULL, " ");
            char *b = strtok(NULL, " ");
            int p1;
            int g;
            x = atoi(a);
            y = atoi(b);
            aborted = 0;
            nodes = 0;
            g = top_gap(x, y, &p1);
            if (g == -2) {
                aborts++;
                continue;
            }
            cases++;
            if (g >= 0 && g < 7) {
                hist[g]++;
            }
            if (g >= 3) {
                fails++;
                printf("FAIL %s x=%d y=%d p1=%d gap=%d\n", tok, x, y, p1, g);
            }
        }
    }
    printf("cases %lld fails %lld aborts %lld gap1 %lld gap2 %lld COMPLETE\n", cases, fails, aborts, hist[1], hist[2]);
    return 0;
}
