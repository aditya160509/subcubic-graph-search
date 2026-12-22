#include <bits/stdc++.h>
#define MAXN 24
#include "nauty.h"
using namespace std;
using U = unsigned;
#define EACH(i, m)                                                             \
  for (U m##i = (m), i; m##i && ((i = __builtin_ctz(m##i)), true);             \
       m##i &= m##i - 1)
struct G {
  U a[24] = {};
  void add(int i, int j) {
    a[i] |= 1u << j;
    a[j] |= 1u << i;
  }
  void del(int i, int j) {
    a[i] ^= 1u << j;
    a[j] ^= 1u << i;
  }
  void sub(int i, int j, int k) {
    del(i, j);
    add(i, k);
    add(j, k);
  }
  void diamond(int x, int y, int k) {
    add(x, k);
    add(y, k + 1);
    for (int i = k; i < k + 2; i++)
      for (int j = k + 2; j < k + 4; j++)
        add(i, j);
    add(k + 2, k + 3);
  }
  U tri(int n) {
    U t = 0;
    for (int i = 0; i < n; i++) {
      U b = a[i];
      EACH(j, b) if (a[i] & a[j]) {
        t |= 1u << i;
        break;
      }
    }
    return t;
  }
};
int n;
std::set<array<U, 20>> seen;
vector<G> db[23];
long long tries, hits;
void check(G g);
void emit(G g, int mode = 0) {
  U h[22], z[22];
  for (int i = 0; i < n; i++) {
    U b = g.a[i], x = 0, w = 0;
    EACH(j, b) {
      w |= x & g.a[j];
      x |= g.a[j];
    }
    h[i] =
        __builtin_popcount(x & b) * 1009 + __builtin_popcount(w & ~(1u << i));
  }
  for (int r = 0; r < 4; r++) {
    for (int i = 0; i < n; i++) {
      U b = g.a[i], v = h[i] * 12347;
      EACH(j, b) v += h[j] * h[j] + h[j] * 31;
      z[i] = v;
    }
    copy(z, z + n, h);
  }
  if (mode == 1) {
    U best = h[n - 1] + h[n - 2];
    for (int i = 0; i < n; i++) {
      U b = g.a[i];
      EACH(j, b) if (h[i] + h[j] > best) {
        U reached = 1u << i, fr = g.a[i] & ~(1u << j);
        while (fr) {
          reached |= fr;
          U next = 0;
          EACH(k, fr) next |= g.a[k];
          fr = next & ~reached;
        }
        if (reached >> j & 1)
          return;
      }
    }
  }
  if (mode == 2) {
    U best = h[n - 2] + h[n - 1]; // plus original vertex, recovered below
    U b = g.a[n - 1] & g.a[n - 2];
    best += h[__builtin_ctz(b)];
    for (int i = 0; i < n; i++) {
      U d = g.a[i];
      EACH(j, d) {
        U e = g.a[j] & d;
        EACH(k, e)
        if (__builtin_popcount(e) == 1 && __builtin_popcount(g.a[k] & d) == 1 &&
            __builtin_popcount(g.a[k] & g.a[j]) == 1 &&
            h[i] + h[j] + h[k] > best)
          return;
      }
    }
  }

  tries++;
  if (n == 22) {
    ;
    return;
  }
  graph a[24] = {}, c[22];
  int lab[22], ptn[22], orb[22];
  for (int i = 0; i < n; i++) {
    U b = g.a[i];
    EACH(j, b) a[i] |= bit[j];
  }
  static DEFAULTOPTIONS_GRAPH(opt);
  opt.getcanon = TRUE;
  statsblk stats;
  densenauty(a, lab, ptn, orb, &opt, &stats, 1, n, c);
  array<U, 20> key = {};
  for (int i = 0; i < n; i++)
    key[i] = c[i] >> (WORDSIZE - 24);
  if (seen.insert(key).second) {
    db[n].push_back(g);
    ;
  }
}
void build(int m, G g) {
  vector<pair<int, int>> ed;
  for (int i = 0; i < m; i++) {
    U b = g.a[i];
    EACH(j, b) if (j > i) ed.emplace_back(i, j);
  }
  if (m == n - 2) {
    for (int i = 0; i < m; i++) {
      G h = g;
      U b = g.a[i];
      int k = m;
      EACH(j, b) if (k < m + 2) {
        h.del(i, j);
        h.add(k, j);
        h.add(i, k++);
      }
      h.add(m, m + 1);
      emit(h, 2);
    }
    for (auto [x, y] : ed)
      for (auto [u, v] : ed)
        if (x < u && x != v && y != u && y != v) {

          G h = g;
          h.sub(x, y, m);
          h.sub(u, v, m + 1);
          h.add(m, m + 1);
          if (h.tri(n)) {
            if (n == 22)
              continue;
            bool diamond = false;
            for (int i : {x, y})
              for (int j : {u, v})
                if (__builtin_popcount(h.a[i] & h.a[j]) == 2)
                  diamond = true;
            if (!diamond)
              continue;
            emit(h);
          } else
            emit(h, 1);
        }
  }
  if (n < 22 && m == n - 4)
    for (auto [x, y] : ed) {
      G h = g;
      h.del(x, y);
      h.diamond(x, y, m);
      emit(h);
    }
  if (n < 22 && m == n - 6)
    for (auto [x, y] : ed) {
      G h = g;
      h.sub(x, y, m);
      h.add(m, m + 1);
      h.diamond(m + 1, m + 1, m + 2);
      emit(h);
    }
}
// A cycle mask records vertices, not their cyclic order.
U good[25];
void init() {
  for (int l = 3; l <= 24; l++)
    for (int t = 0; t <= l; t++) {
      bool ok = l > 3 || t > 0;
      for (int p : {4, 8, 16, 32, 64})
        if (l + t <= p && p <= l + 2 * t)
          ok = false;
      if (ok)
        good[l] |= 1u << t;
    }
}
struct Solver {
  vector<U> C;
  void dfs(const G &g, int r, int first, int v, U path) {
    if (v > first && (g.a[v] >> r & 1))
      C.push_back(path);
    U b = g.a[v] & ~path & (~0u << r);
    EACH(j, b) dfs(g, r, first, j, path | 1u << j);
  }
  void load(const G &g) {
    C.clear();
    for (int i = 0; i < n; i++) {
      U b = g.a[i] & (~0u << (i + 1));
      EACH(j, b) dfs(g, i, j, j, (1u << i) | (1u << j));
    }
  }
  int test(U yes, U no) {
    U branch = 0;
    for (U c : C) {
      int l = __builtin_popcount(c), p = __builtin_popcount(c & yes),
          q = l - __builtin_popcount(c & no);
      U mask = (2u << q) - (1u << p);
      if (!(good[l] & mask))
        return -1;
      if (!branch && (mask & ~good[l]))
        branch = c & ~(yes | no);
    }
    if (!branch)
      return yes;
    U x = branch & -branch;
    int a = test(yes | x, no);
    return a >= 0 ? a : test(yes, no | x);
  }
};
void control() {
  string s = "U[SX?KA?O@_C?D?@_@??B???????@W??O??D??CW";
  G raw, g;
  int k = 0, id[22];
  U t = 0;
  for (int j = 0; j < 22; j++)
    for (int i = 0; i < j; i++, k++)
      if ((s[1 + k / 6] - 63) >> (5 - k % 6) & 1)
        raw.add(i, j);
  n = 0;
  for (int i = 0; i < 22; i++) {
    U b = raw.a[i], tr = 0;
    EACH(j, b) if (raw.a[j] & b) tr |= 1u << j;
    if (tr && __builtin_ctz(tr) < i)
      id[i] = id[__builtin_ctz(tr)];
    else {
      if (tr)
        t |= 1u << n;
      id[i] = n++;
    }
  }
  for (int i = 0; i < 22; i++) {
    U b = raw.a[i];
    EACH(j, b) if (id[i] != id[j]) g.add(id[i], id[j]);
  }
  int d = 0;
  for (int i = 0; i < n; i++)
    d += 3 - __builtin_popcount(g.a[i]);
  Solver a;
  a.load(g);
  if (n != 16 || d != 4 || __builtin_popcount(t) != 3 ||
      a.test(t, ((1u << n) - 1) ^ t) != (int)t || a.test(0, 0) < 0)
    abort();
  cout << "CONTROL m=16 D=4 n=22 known=" << t << " found=" << a.test(0, 0)
       << endl;
}
using Edge = pair<int, int>;
using Kernel = vector<Edge>;
Kernel edges(G g, int m) {
  Kernel a;
  for (int i = 0; i < m; i++) {
    U b = g.a[i];
    EACH(j, b) if (i < j) a.emplace_back(i, j);
  }
  return a;
}
G expand(const Kernel &a, int m, const int *len) {
  G g;
  int v = m;
  for (int i = 0; i < (int)a.size(); i++) {
    auto [x, y] = a[i];
    for (int j = 0; j < len[i]; j++) {
      g.add(x, v);
      x = v++;
    }
    g.add(x, y);
  }
  return g;
}
int mandatory(const Kernel &a, int *len) {
  int d = 0;
  for (int i = 0; i < (int)a.size(); i++) {
    len[i] = a[i].first == a[i].second ? 2 : (i && a[i] == a[i - 1]);
    d += len[i];
  }
  return d;
}
void generate(int target) {
  vector<Kernel> prev = {{{0, 1}, {0, 1}, {0, 1}}, {{0, 0}, {0, 1}, {1, 1}}};
  for (n = 4; n <= target; n += 2) {
    seen.clear();
    if (n == 4) {
      G g;
      for (int i = 0; i < 4; i++)
        for (int j = 0; j < i; j++)
          g.add(i, j);
      emit(g);
    }
    for (int m = max(4, n - 6); m < n; m += 2)
      for (auto &g : db[m])
        build(m, g);
    vector<Kernel> now;
    std::set<array<U, 24>> keys;
    for (auto &a : prev)
      for (int i = 0; i < (int)a.size(); i++)
        for (int loop = 0; loop < 2; loop++) {
          Kernel h = a;
          auto [x, y] = h[i];
          int p = n - 2, q = n - 1;
          h[i] = {x, p};
          h.emplace_back(y, loop ? p : q);
          h.emplace_back(p, q);
          h.emplace_back(loop ? q : p, q);
          sort(h.begin(), h.end());
          int len[30];
          int d = mandatory(h, len);
          if (d > 4)
            continue;
          G g = expand(h, n, len);
          graph mat[24] = {}, can[24];
          int lab[24], ptn[24], orb[24];
          for (int j = 0; j < n + d; j++) {
            U b = g.a[j];
            EACH(k, b) mat[j] |= bit[k];
          }
          static DEFAULTOPTIONS_GRAPH(opt);
          opt.getcanon = TRUE;
          statsblk stats;
          densenauty(mat, lab, ptn, orb, &opt, &stats, 1, n + d, can);
          array<U, 24> key = {};
          for (int j = 0; j < n + d; j++)
            key[j] = can[j] >> (WORDSIZE - 24);
          if (keys.insert(key).second)
            now.push_back(move(h));
        }
    for (auto g : db[n])
      now.push_back(edges(g, n));
    cerr << "kernel " << n << " simple " << db[n].size() << " total "
         << now.size() << endl;
    if (n >= 12) {
      ofstream f("k" + to_string(n + 4), ios::binary);
      for (auto &a : now)
        for (auto [x, y] : a) {
          f.put(x);
          f.put(y);
        }
      f.close();
      if (!f)
        abort();
    }
    prev.swap(now);
  }
}
long long tested, finals;
// Same constraints as Solver, with propagation and the cycles that fail most often tested first.
struct Fast {
  vector<U> C;
  vector<int> id;
  int killer;
  int test(U yes, U no, int sz) {
    for (bool ch = true; ch;) {
      ch = false;
      for (int i = 0; i < sz; i++) {
        U c = C[i], f = c & ~(yes | no);
        int l = __builtin_popcount(c), p = __builtin_popcount(c & yes), k = __builtin_popcount(f);
        U ok = good[l] >> p & ((2u << k) - 1);
        if (!ok) { killer = i; return -1; }
        if (!k) continue;
        if (ok == 1u) no |= f, ch = true;
        else if (ok == 1u << k) yes |= f, ch = true;
      }
    }
    U br = 0;
    int best = 99;
    for (int i = 0; i < sz; i++) {
      U c = C[i], f = c & ~(yes | no);
      int k = __builtin_popcount(f);
      if (!k || k >= best) continue;
      U full = (2u << k) - 1;
      if ((good[__builtin_popcount(c)] >> __builtin_popcount(c & yes) & full) != full) best = k, br = f;
    }
    if (!br) return yes;
    U x = br & -br;
    int a = test(yes | x, no, sz);
    return a >= 0 ? a : test(yes, no | x, sz);
  }
};
// least: skip bridges, loops, adjacent degree-two vertices and double edges with two of them (n > 20).
bool least = false;
long long skipped;
struct Search {
  Kernel a;
  int m, len[30], pos[4];
  U barred = 0; // least: edges that may carry no further port
  vector<pair<U, U>> adj[20];
  struct Cyc { U v, e; int w; };
  vector<Cyc> cycles;
  void dfs(int r, int v, U verts, U used, int depth) {
    for (auto [j, b] : adj[v]) {
      if (used & b) continue;
      if (j == r) { cycles.push_back({verts, used | b, 0}); continue; }
      if (j < r || (verts >> j & 1) || depth >= 11) continue;
      dfs(r, j, verts | 1u << j, used | b, depth + 1);
    }
  }
  Solver s;
  Fast q;
  U mask(const Cyc &c, int k) {
    U w = c.v;
    for (int i = 0; i < k; i++) w |= ((c.e >> pos[i]) & 1u) << (m + i);
    return w;
  }
  void bump(int i) { // move the failing cycle forward
    if (i) swap(cycles[i], cycles[i / 2]);
  }
  void check() {
    tested++;
    q.C.clear();
    int N = cycles.size(), first = min(N, 48);
    for (int i = 0; i < first; i++) q.C.push_back(mask(cycles[i], 4));
    if (q.test(0, 0, first) < 0) { bump(q.killer); return; }
    for (int i = first; i < N; i++) q.C.push_back(mask(cycles[i], 4));
    if (first < N && q.test(0, 0, N) < 0) { bump(q.killer); return; }
    finals++;
    G g = expand(a, m, len);
    s.load(g);
    int t = s.test(0, 0);
    if (t < 0) return;
    cout << "HIT " << n << " " << t;
    for (int i = 0; i < n; i++) cout << " " << g.a[i];
    cout << endl;
    if (n > 16) exit(2);
  }
  // Positions never decrease, so cycles using only edges below lo are final once k positions are chosen.
  bool dead(int k, int lo) {
    q.C.clear();
    U low = (1u << lo) - 1;
    for (auto &c : cycles) if (!(c.e & ~low)) q.C.push_back(mask(c, k));
    return q.C.size() && q.test(0, 0, q.C.size()) < 0;
  }
  void rec(int k, int lo) {
    if (k == 4) { check(); return; }
    U low = 0;
    for (int i = lo; i < (int)a.size(); i++) {
      if (i) {
        // test only if a cycle has just become final
        bool now = i == lo;
        if (!now) for (auto &c : cycles) if ((c.e >> (i - 1)) == 1) { now = true; break; }
        if (now && dead(k, i)) return;
      }
      if (barred >> i & 1) continue;
      pos[k] = i;
      len[i]++;
      rec(k + 1, i + least);
      len[i]--;
    }
    (void)low;
  }
  void order() { // edges of short cycles first
    vector<int> o;
    vector<char> in(a.size());
    U have = 0;
    build();
    while (o.size() < a.size()) {
      int bw = 99; U be = 0;
      for (auto &c : cycles) {
        U r = c.e & ~have;
        if (!r) continue;
        int w = 4 * __builtin_popcount(r) + __builtin_popcount(c.e);
        if (w < bw) bw = w, be = r;
      }
      if (!be) be = ((1u << a.size()) - 1) & ~have;
      have |= be;
      EACH(x, be) o.push_back(x);
    }
    Kernel b;
    int l2[30];
    for (int i = 0; i < (int)o.size(); i++) b.push_back(a[o[i]]), l2[i] = len[o[i]];
    a = b;
    copy(l2, l2 + o.size(), len);
  }
  void build() {
    for (auto &x : adj) x.clear();
    cycles.clear();
    for (int i = 0; i < (int)a.size(); i++) {
      auto [x, y] = a[i];
      adj[x].emplace_back(y, 1u << i);
      adj[y].emplace_back(x, 1u << i);
    }
    for (int i = 0; i < m; i++) dfs(i, i, 1u << i, 0, 1);
    auto key = [](const Cyc &c) { return make_tuple(__builtin_popcount(c.e), c.v, c.e); };
    sort(cycles.begin(), cycles.end(), [&](const Cyc &x, const Cyc &y) { return key(x) < key(y); });
    cycles.erase(unique(cycles.begin(), cycles.end(), [](const Cyc &x, const Cyc &y) { return x.v == y.v && x.e == y.e; }), cycles.end());
  }
  bool bridge() {
    for (int z = 0; z < (int)a.size(); z++) {
      if (a[z].first == a[z].second) return true;
      U seen = 1;
      for (U old = 0; old != seen;) {
        old = seen;
        for (int i = 0; i < (int)a.size(); i++)
          if (i != z) {
            U b = 1u << a[i].first | 1u << a[i].second;
            if (b & seen) seen |= b;
          }
      }
      if (seen != (1u << m) - 1) return true;
    }
    return false;
  }
  void run() {
    m = n - 4;
    if (least) {
      bool triple = false;
      for (int i = 2; i < (int)a.size(); i++) triple |= a[i] == a[i - 2];
      if (triple || bridge()) { skipped++; return; }
    }
    if (mandatory(a, len) > 4) return;
    order();
    build();
    int k = 0;
    for (int i = 0; i < (int)a.size(); i++)
      for (int j = 0; j < len[i]; j++) pos[k++] = i;
    if (least)
      for (int i = 0; i < (int)a.size(); i++) {
        if (len[i]) barred |= 1u << i;
        if (n > 20)
          for (int j = 0; j < (int)a.size(); j++)
            if (i != j && a[i] == a[j]) barred |= 1u << i;
      }
    rec(k, 0);
  }
};
int main(int argc, char **argv) {
  init();
  control();
  if (argc == 1)
    return 0;
  if (string(argv[1]) == "gen") {
    generate(atoi(argv[2]));
    return 0;
  }
  n = atoi(argv[1]);
  least = argc > 4 && string(argv[4]) == "least";
  int r = atoi(argv[2]), d = atoi(argv[3]), cnt = 0;
  ifstream f("k" + to_string(n), ios::binary);
  if (!f)
    abort();
  for (int i = r;; i += d) {
    f.seekg(1LL * i * 3 * (n - 4));
    if (f.peek() == EOF)
      break;
    Search s;
    for (int j = 0; j < 3 * (n - 4) / 2; j++) {
      int x = f.get(), y = f.get();
      if (y < 0)
        abort();
      s.a.emplace_back(x, y);
    }
    s.run();
    cnt++;
    if (cnt % 1000 == 0)
      cerr << n << " " << cnt << " " << tested << " " << clock() / 1e6 << endl;
  }
  if (!cnt && r==0)
    abort();
  cout << "COMPLETE " << n << " " << r << " " << d << " " << cnt << " "
       << tested << " " << finals << " " << clock() / 1e6 << " skipped " << skipped << endl;
}
