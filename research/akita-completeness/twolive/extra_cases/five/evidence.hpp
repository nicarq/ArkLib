#include "../six.hpp"
#include <map>
#include <set>
#include <sstream>
template <class F> void subs(int S, F f) {
  for (int t = S;; t = (t - 1) & S) {
    f(t);
    if (!t)
      return;
  }
}
struct Strict : Budget {
  Table rest[9][2][4][257];
  Strict(const Site &s, int p, int q) : Budget(s, p, q) {
    for (int i = 0; i < 9; i++)
      for (int side = 0; side < 2; side++)
        for (int key = 0; key < 4; key++) {
          auto &m = rest[i][side][key];
          for (auto &v : m)
            v.fill(impossible);
          auto &r = site.K.rows[i];
          for (auto z : r.choices) {
            if (z.fee - ((z.edge >> side & 1) ? r.cut[side].out : 0) > q)
              continue;
            int w = z.width;
            for (int t = 0; t < 2; t++)
              if (key & z.edge & (1 << t))
                w -= r.cut[t].len;
            m[w][z.edge] = max(m[w][z.edge], z.added);
          }
          for (int w = 1; w <= 256; w++)
            for (int t = 0; t <= 3; t++)
              m[w][t] = max(m[w][t], m[w - 1][t]);
        }
  }
  int single(int anchor, const Caps &caps, const Caps &level, int quiet) const {
    int l = 0, h = impossible;
    for (int i = 0; i < 9; i++) {
      int key = (i && level[i] > level[i - 1]) |
                ((i < 8 && level[i] > level[i + 1]) << 1);
      int st = quiet >> i & 1, skip = st                ? -1
                                      : i == anchor + 1 ? 0
                                      : i == anchor - 1 ? 1
                                                        : -1;
      auto &v =
          skip < 0 ? mats[i][st][key][caps[i]] : rest[i][skip][key][caps[i]];
      int ll = max(l + v[0], h + v[1]), hh = max(l + v[2], h + v[3]);
      l = ll;
      h = hh;
    }
    return l;
  }
};
struct Stage {
  const Strict &cost;
  Model s;
  int p, M, Z;
  Stage(const Strict &c, Model s, int M)
      : cost(c), s(s), p(s.p), M(M), Z(middle ^ M) {}

  int upper(const Caps &caps, const Caps &g, int quiet) const {
    int top = p;
    allPairs(M, [&](int, int, int S) {
      top = min(top, cost.rank(S) +
                         cost.upper(S, caps, g, s.mode == 4 ? Z : quiet | Z));
      return true;
    });
    bits(M & quiet, [&](int i) {
      if (g[i] == 1)
        top = min(top, cost.single(i, caps, g, s.mode == 4 ? Z : quiet | Z));
    });
    return top;
  }
  bool common(int low) const {
    Caps c, g;
    for (int i = 0; i < 9; i++) {
      int f = 1 << i;
      c[i] = low & f ? p + 1 : endpoints & f ? s.J : 256;
      g[i] = f & endpoints ? 2 : 1;
    }
    return upper(c, g, low) >= p;
  }
  int order(int A, int T, int low, int x) const {
    Caps c, g;
    bool top = number(T) == s.m;
    for (int i = 0; i < 9; i++) {
      int f = 1 << i;
      if (f & A) {
        c[i] = f & low ? p + 1 : 256;
        g[i] = 1;
      } else if (f & T) {
        c[i] = f & low ? p + 1 : p + s.a;
        g[i] = f & low ? 1 : 2;
      } else {
        bool e = f & endpoints;
        c[i] = e ? (top      ? s.J
                    : s.mode ? s.J
                             : p + s.a)
                 : (f & low ? p + 1
                    : top   ? s.j
                            : p + s.a);
        if (x == 0)
          c[i] = 0;
        else if (!e || (!s.mode && top))
          c[i] = min(c[i], x + (x + cost.b(T, i)) / 10);
        g[i] = 3;
      }
    }
    return upper(c, g, low);
  }
  bool test(int A, int T, int low) const {
    int r = order(A, T, low, 0);
    return order(A, T, low, r + (number(T) == s.m ? s.N : number(T))) >= p;
  }
  bool every(int A, int low) const {
    Caps c, g;
    int first = A | low;
    for (int i = 0; i < 9; i++) {
      int f = 1 << i;
      if (f & first) {
        c[i] = f & low ? p + 1 : 256;
        g[i] = 1;
      } else if (f & middle) {
        c[i] = p + s.a;
        g[i] = 2;
      } else {
        c[i] = s.J;
        g[i] = 3;
      }
    }
    return upper(c, g, low) >= p;
  }
};
struct Refined : Stage {
  Refined(const Strict &c, Model s, int M) : Stage(c, s, M) {}
  int endpoint(int A, int T, int low, int r, int first, int x) const {
    int U = T | first;
    Caps c, g;
    for (int i = 0; i < 9; i++) {
      int f = 1 << i;
      if (f & A) {
        c[i] = f & low ? p + 1 : 256;
        g[i] = 1;
      } else if (f & T) {
        c[i] = f & low ? p + 1 : p + s.a;
        g[i] = f & low ? 1 : 2;
      } else if (f & first) {
        c[i] = s.J;
        g[i] = 3;
      } else if (x == 0) {
        c[i] = 0;
        g[i] = 4;
      } else if (f & middle) {
        int y = r + 6;
        c[i] = min(p + 1, y + (y + cost.b(T, i)) / 10);
        g[i] = 3;
      } else {
        c[i] = min(p + 1, x + (x + cost.b(U, i)) / 10);
        g[i] = 4;
      }
    }
    return upper(c, g, low);
  }
  bool possible(int A, int T, int low, int first, int x) const {
    int r = order(A, T, low, 0);
    if (first == 0)
      return false;
    if (x == 1)
      return endpoint(A, T, low, r, first, r + 2) >= p;
    int u = endpoint(A, T, low, r, first, 0);
    return endpoint(A, T, low, r, first, u + 3) >= p;
  }
  int orders(int A, int T, int low) const {
    int flags = 0;
    if (possible(A, T, low, 1, 1))
      flags |= 1;
    if (possible(A, T, low, 256, 1))
      flags |= 2;
    if (possible(A, T, low, 1, 2) && possible(A, T, low, 256, 2))
      flags |= 4;
    return flags;
  }
};
int positions[256]{}, incident[9]{};
int pairId[32]{};
void initpos() {
  int r = 0;
  for (int i = 1; i <= 7; i++)
    for (int j = i + 1; j <= 7; j++) {
      int P = m2(i, j);
      positions[P] = 1 << r;
      incident[i] |= 1 << r;
      incident[j] |= 1 << r;
      pairId[r] = P;
      r++;
    }
}
struct Dual {
  int pairs = 0, loops = 0, col = 0, par = 0, neigh[9]{};
  vector<int> classes;
  Dual(vector<int> c) : classes(c) {
    col = middle;
    for (int g : c)
      col ^= g;
    for (int g : c) {
      int N = middle ^ col ^ g;
      if (number(N) == 1)
        loops |= N;
      if (number(N) == 2)
        par |= N;
      bits(g, [&](int i) {
        neigh[i] = N;
        bits(N, [&](int j) { pairs |= positions[m2(i, j)]; });
      });
    }
    par &= ~loops;
  }
  bool allows(int M) const {
    int many = 0;
    for (int s : classes)
      many += !!(s & M);
    if (many == 0 || many >= 3)
      return true;
    for (int s : classes)
      if (number(s & M) == 1)
        return false;
    return true;
  }
};
void generate_duals(int u, vector<int> c, vector<Dual> &list) {
  if (u > 7) {
    if (c.size() >= 2)
      list.emplace_back(c);
    return;
  }
  int f = 1 << u;
  generate_duals(u + 1, c, list);
  for (auto &s : c) {
    s |= f;
    generate_duals(u + 1, c, list);
    s ^= f;
  }
  c.push_back(f);
  generate_duals(u + 1, c, list);
}
struct Filter {
  int every = 0;
  int order[9][3]{};
  bool ready = false;
};
struct Trial : Refined {
  Filter cache[256]{};
  int options;
  Trial(const Strict &c, Model s, int M, int options)
      : Refined(c, s, M), options(options) {}
  Filter &get(int low) {
    auto &f = cache[low];
    if (f.ready)
      return f;
    f.ready = true;
    if (!common(low))
      return f;
    for (int i = 1; i <= 7; i++)
      for (int j = i + 1; j <= 7; j++) {
        int rem = m2(i, j), A = middle ^ rem, b = positions[rem];
        if (!every(A, low))
          continue;
        f.every |= b;
        for (int k : {i, j})
          if (options >> k & 1) {
            int T = middle ^ (1 << k);
            if (test(A, T, low)) {
              int flag = s.mode == 1 ? orders(A, T, low) : 1;
              for (int t = 0; t < 3; t++)
                if (flag >> t & 1)
                  f.order[k][t] |= b;
            }
          }
      }
    return f;
  }
  int allowed(const Dual &d, int low) {
    auto &f = get(low);
    if (d.pairs & ~f.every)
      return 0;
    int E = s.mode ? options & ~d.col : options & (d.loops | d.par);
    bits(E, [&](int i) {
      int must = d.pairs & incident[i];
      if ((must & ~f.order[i][0]) && (must & ~f.order[i][1]) &&
          (must & ~f.order[i][2]))
        E ^= 1 << i;
    });
    return E;
  }
  int final(int low, const Dual &d, int E) {
    int high = middle ^ low;
    if (d.loops & high)
      return 0;
    int col = high & d.col;
    if (number(col) > (s.mode == 3 ? 1 : s.mode == 4 ? 4 : s.mode ? 3 : 2))
      return 0;
    int active = high & ~col;
    int forced = 0;
    bits(active, [&](int i) { forced |= d.neigh[i]; });
    if (forced & ~E)
      return 0;
    if (active & forced & ~d.par)
      return 0;
    bits(E, [&](int i) {
      int f = 1 << i;
      if (!s.mode && col && number(d.neigh[i]) >= 3)
        E ^= f;
      else if (high & f) {
        int possible = 0;
        for (int group : d.classes) {
          int P = middle ^ d.col ^ group;
          if (number(P) == 2 && (P & f) && !(P & ~high) && number(P & M) != 1)
            possible |= P ^ f;
        }
        if (!possible)
          E ^= f;
      }
    });
    if (!E || (forced & ~E))
      return 0;
    int viable = E & allowed(d, low);
    if (!viable || (forced & ~viable))
      return 0;
    return viable;
  }
};
struct Case6 {
  int mode, b, k, p, M, options, index, E, L, col, loop, P;
  vector<int> classes;
  string source;
  Case6(string s) : source(s) {
    stringstream r(s);
    r >> mode >> b >> k >> p >> M >> options >> index >> E >> L >> col >>
        loop >> P;
    int v;
    while (r >> v)
      classes.push_back(v);
  }
};
vector<Case6> input6() {
  vector<Case6> rows;
  string s;
  while (getline(cin, s))
    if (!s.empty())
      rows.emplace_back(s);
  return rows;
}
