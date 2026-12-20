#include "limits.hpp"
struct Model {
  int a, m, mode, p, q, J, j, N;
  Model(int a, int m, int mode, int p) : a(a), m(m), mode(mode), p(p) {
    q = p + a - 8 * m - array<int, 5>{0, 4, 3, 7, 8}[mode];
    J = p + array<int, 5>{m - a <= 2 ? 1 : a, a, a + 5, a + 1, a}[mode];
    j = p + ((!mode && m - a <= 2) || m == a + 1 ? 1 : a);
    N = !mode && m - a <= 2 ? m - a + 1 : m;
  }
};
struct Mixed {
  const Budget &cost;
  Model s;
  int p, M, Z;
  Mixed(const Budget &b, Model s, int M)
      : cost(b), s(s), p(s.p), M(M), Z(middle ^ M) {}
  int bound(const Caps &caps, const Caps &g, int force = 0,
            int more = 0) const {
    int top = p;
    allPairs(M, [&](int, int, int S) {
      top = min(top, cost.rank(S) + more + cost.upper(S | force, caps, g, Z));
      return true;
    });
    return top;
  }
  int scope(int A, int T, int low, int x) const {
    Caps c, g;
    bool maxT = number(T) == s.m;
    for (int i = 0; i < 9; i++) {
      int f = 1 << i;
      if (A & f) {
        c[i] = low & f ? p + 1 : 256;
        g[i] = 1;
      } else if (T & f) {
        c[i] = p + s.a;
        g[i] = 2;
      } else {
        bool e = endpoints & f;
        c[i] = e ? s.J : maxT ? s.j : p + s.a;
        if (x == 0)
          c[i] = 0;
        else if (!e || (!s.mode && maxT))
          c[i] = min(c[i], x + (x + cost.b(T, i)) / 10);
        g[i] = 3;
      }
    }
    return bound(c, g);
  }
  int prefix(int A, int T, int low = 0) const { return scope(A, T, low, 0); }
  bool fits(int A, int T, int low = 0) const {
    int r = prefix(A, T, low);
    return scope(A, T, low, r + (number(T) == s.m ? s.N : number(T))) >= p;
  }
  bool basic() const {
    if (scope(middle, middle, 0, 256) < p)
      return false;
    if (s.mode == 2) {
      Caps c, g;
      c.fill(256);
      g.fill(1);
      if (bound(c, g, endpoints, 5) < p)
        return false;
    }
    return true;
  }
  bool local(int P) const {
    Caps c, g;
    for (int i = 0; i < 9; i++) {
      int f = 1 << i;
      c[i] = P & f ? 15 : endpoints & f ? s.J : 256;
      g[i] = f & endpoints ? 2 : 1;
    }
    if (bound(c, g) < p)
      return false;
    if (P & M)
      return cost.upper(P, c, g, Z) + 5 >= p;
    return bound(c, g, P, 5) >= p;
  }
};
