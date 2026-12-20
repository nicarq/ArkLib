#pragma once
#include "graph.hpp"
#include <bitset>
struct Test {
  Graph &G;
  int a, L, c, u, dup, p, o, H, lo, sp;
  Test(Graph &G, int a, int L, int kind, int p) : G(G), a(a), L(L), p(p) {
    c = kind == 0 ? 0 : kind == 3 ? 2 : 1;
    u = kind >= 2;
    dup = kind == 2;
    o = G.outside;
    H = G.H;
    lo = 8 * L + 4 * c - a - u + o;
    int t = (H + 20) / 11;
    sp = t + 1 + (t + 21) / 10;
  }
  bool valid() const { return p >= lo && (!u || G.e == 2); }
  int endpoint() const { return min(H, p + (!c ? 1 : a + (dup ? 5 : u))); }
  bool fits(int low = 0, int late = 0, int cap1 = 0) const {
    Nine caps{}, phase{};
    caps.fill(H);
    eachbit(low, [&](int i) { caps[i] = p + 1; });
    eachbit(late, [&](int i) {
      caps[i] = min(cap1, H);
      phase[i] = 1;
    });
    eachbit(G.ends, [&](int i) {
      caps[i] = endpoint();
      phase[i] = 3;
    });
    eachbit(dup ? 1 : 0, [&](int i) {
      caps[i] = sp;
      phase[i] = 4;
    });
    return G.tally(caps, phase) >= p;
  }
  bool basis(int B, int low) const {
    int r = countset(B);
    int late = G.inside & ~(B | low);
    if (!fits(low, late, p + r))
      return false;
    Nine caps{}, phase{};
    caps.fill(H);
    eachbit(low, [&](int i) { caps[i] = p + 1; });
    eachbit(late, [&](int i) {
      caps[i] = min(H, p + r);
      phase[i] = 1;
    });
    eachbit(G.ends, [&](int i) {
      caps[i] = min(H, p + r + (dup ? 5 : u));
      phase[i] = 1;
    });
    if (dup) {
      caps[0] = sp;
      phase[0] = 2;
    }
    return G.tally(caps, phase) >= p;
  }
};

using Sets = bitset<512>;
constexpr int I = 254, E = 257;
constexpr int bit(int i) { return 1 << i; }
int missing(const Graph &G, int i, int T) {
  int result = 0;
  for (int j = 0; j < 3; j++)
    if (G.border[i][j].size) {
      auto e = G.border[i][j];
      if (e.cost <= G.outside && (j == 1 || !(T & bit(i + j - 1))))
        result += 11 - e.size;
    }
  return result;
}
struct Costs {
  Nine first{}, whole{}, stage{};
  Costs(int H) {
    first.fill(H);
    whole.fill(H);
  }
  int upper(const Graph &g) const {
    int clear = 0, crossed = -500;
    for (int i = 0; i < 9; i++) {
      int side = (i && stage[i] > stage[i - 1]) +
                 2 * (i < 8 && stage[i] > stage[i + 1]);
      auto x = g.transfer[i][side][min({first[i], g.H, capmax})];
      auto y = g.transfer[i][0][min({whole[i], g.H, capmax})];
      int next = max(clear + min(x.a, y.a), crossed + min(x.c, y.c));
      crossed = max(clear + min(x.b, y.b), crossed + min(x.d, y.d));
      clear = next;
    }
    return clear;
  }
  void cap(int X, int v) {
    eachbit(X, [&](int i) { whole[i] = min(whole[i], v); });
  }
  void add(int X, int phase, int v) {
    eachbit(X, [&](int i) {
      stage[i] = phase;
      first[i] = min(first[i], v);
    });
  }
};
struct Probe {
  Test &t;
  const Graph &G;
  int a, m, p, g, low, high;
  int strip;
  Costs base;
  array<Sets, 512> joins{};
  Sets live{}, maxT{};
  vector<int> allB, allT;
  Probe(Test &t, int g, int low)
      : t(t), G(t.G), a(t.a), m(t.L), p(t.p), g(g), low(low), high(I ^ low),
        strip(G.block >= 24 ? (G.outside < 11 ? 4 : 15) : 0), base(t.H) {
    base.cap(low, p + 1);
    allB = G.bases[a];
    if (g != a)
      allB.insert(allB.end(), G.bases[g].begin(), G.bases[g].end());
    for (int r = a; r <= m; r++)
      allT.insert(allT.end(), G.bases[r].begin(), G.bases[r].end());
  }
  void endpoints(Costs &c) const {
    c.add(E, 4, t.endpoint());
    if (t.dup)
      c.add(1, 5, t.sp);
  }
  bool ordinary(const Costs &base, int mark = 0) const {
    auto c = base;
    endpoints(c);
    if (mark)
      c.add(mark, 5, t.sp);
    return c.upper(G) >= p;
  }
  int prefix(Costs c, int T) const {
    c.add(511 ^ T, 7, 0);
    return min(p, c.upper(G));
  }
  bool anchor(int A) const {
    if (!t.basis(A, low))
      return false;
    int r = countset(A);
    auto c = base;
    c.add(I ^ A, 1, p + r);
    c.add(E, 1, p + r + (t.dup ? 5 : t.u));
    if (t.dup)
      c.add(1, 2, t.sp);
    if (c.upper(G) < p)
      return false;
    c = base;
    c.add(I ^ A, 1, p + r);
    endpoints(c);
    return c.upper(G) >= p;
  }
  bool stage(int A, int T, bool coarse = false) const {
    int r = countset(A), s = countset(T);
    auto c = base;
    c.add(T ^ A, 1, p + r);
    int d = prefix(c, T);
    int rem = I ^ T;
    c.add(rem, 2, p + r);
    eachbit(rem, [&](int i) {
      int value = d + s;
      if (!coarse && (high & bit(i))) {
        value -= max(0, g - 1);
        c.first[i] = min(c.first[i], p + 1);
      }
      if (!coarse && s == m && !t.c)
        value = d + s - ((high & bit(i)) ? a - 1 : g);
      c.first[i] = min(c.first[i], value + (value + missing(G, i, T)) / 10);
    });
    endpoints(c);
    if (s == m && !t.c) {
      int x = d + s - a + 1;
      eachbit(E, [&](int i) {
        c.stage[i] = 2;
        c.first[i] = min(c.first[i], x + (x + missing(G, i, T)) / 10);
      });
    }
    if (c.upper(G) < p)
      return false;
    if (s == m && t.c == 1 && !t.u && p + a - t.o < 8 * m + 8) {
      bool singleton = false, paired = true;
      eachbit(E, [&](int i) {
        auto v = c;
        int x = d + s - a + 1, j = 8 - i;
        v.add(E, 2, p + a);
        v.add(bit(i), 2, min(p + 1, x + (x + missing(G, i, T)) / 10));
        if (v.upper(G) >= p)
          singleton = true;
        v = c;
        v.add(bit(j), 2, p + a);
        int h = prefix(v, T | bit(j)) + s - a + 2;
        v.add(bit(i), 3, min(p + 1, h + (h + missing(G, i, T | bit(j))) / 10));
        if (v.upper(G) < p)
          paired = false;
      });
      if (!singleton && !paired)
        return false;
    }
    return true;
  }
  bool pair(int i, int j) const {
    bool good = true;

    auto c = base;
    if (strip)
      c.cap(bit(i) | bit(j), strip);
    for (int k : {i, j}) {
      auto y = c;
      y.add(bit(k), 1, t.sp);
      endpoints(y);
      if (y.upper(G) < p)
        good = false;
    }
    return good;
  }
  bool uncovered(int rows) {
    if (rows & high)
      return false;
    bool changed = false;
    eachbit(rows, [&](int i) {
      int upper = 0;
      for (int A : allB)
        if (live[A]) {
          int r = prefix(base, A);
          upper = max(upper, r + (r + missing(G, i, A)) / 10);
        }
      upper = min(p, upper);
      if (upper < base.whole[i]) {
        base.whole[i] = upper;
        changed = true;
      }
    });
    return changed;
  }
  bool init() {
    if (!ordinary(base))
      return false;
    for (int A : allB)
      if (anchor(A))
        for (int T : allT)
          if ((A & T) == A && stage(A, T)) {
            live[A] = true;
            maxT[T] = true;
            joins[A][T] = true;
          }
    return reduce();
  }
  int exchange(int A, int i) const {
    int options = 0;
    eachbit(A, [&](int j) {
      if (live[A ^ bit(i) ^ bit(j)])
        options |= bit(j);
    });
    return options;
  }
  bool reduce() {
    bool changed = true;
    while (changed) {
      changed = false;
      int both = high, one = 0, reachable = 0;
      for (int r : {a, g}) {
        int unite = 0, colo = I;
        bool some = false;
        for (int A : G.bases[r])
          if (live[A]) {
            int reach = 0;
            for (int T : allT)
              if (maxT[T] && joins[A][T])
                reach |= T;
            bool good = reach != 0;
            eachbit(high & ~A, [&](int i) {
              int options = exchange(A, i);
              if (!options)
                good = false;
              if (!(reach & bit(i))) {
                bool duplicate = false;
                eachbit(options & high, [&](int j) {
                  if (pair(i, j))
                    duplicate = true;
                });
                if (!duplicate)
                  good = false;
              }
            });
            if (!good) {
              live[A] = false;
              changed = true;
              continue;
            }
            unite |= A;
            colo &= A;
            some = true;
          }
        if (!some || (high & ~unite) || countset(high & colo) > (t.c ? 4 : 2))
          return false;
        both &= colo;
        one |= unite;
      }
      if (!t.c && both) {
        bool accepted = false;
        eachbit(E, [&](int i) {
          auto c = base;
          if (strip)
            c.cap(bit(i), strip);
          if (ordinary(c, bit(i)))
            accepted = true;
        });
        if (!accepted)
          return false;
      }
      base.cap(I ^ one, p);
      bool any = false;
      for (int T : allT)
        if (maxT[T]) {
          bool good = true;
          for (int r : {a, g}) {
            int unite = 0;
            bool some = false;
            for (int B : G.bases[r])
              if (live[B] && joins[B][T]) {
                unite |= B;
                some = true;
              }
            if (!some || (high & T & ~unite))
              good = false;
          }
          if (good) {
            reachable |= T;
            if (countset(T) == m)
              any = true;
          } else {
            maxT[T] = false;
            changed = true;
          }
        }
      if (!any || (high & ~reachable))
        return false;
      if (uncovered(I ^ reachable)) {
        if (!ordinary(base))
          return false;
        for (int A : allB)
          if (live[A]) {
            bool good = anchor(A);
            for (int T : allT)
              if (maxT[T] && joins[A][T])
                if (!good || !stage(A, T))
                  joins[A][T] = false;
          }
        changed = true;
      }
    }
    return true;
  }
};

using Width = array<int, 4>;
using Profile = array<Width, 9>;
struct Shape {
  Profile width;
  Nine loss;
  Width maxima;
  bool dominates(const Shape &other) const {
    for (int i = 0; i < 9; i++) {
      if (loss[i] > other.loss[i])
        return false;
      for (int j = 0; j < 4; j++)
        if (width[i][j] < other.width[i][j])
          return false;
    }
    return true;
  }
};
struct Shapes {
  const Graph &G;
  Profile raw{};
  vector<Shape> choices;
  int o, band;
  Shapes(const Graph &G) : G(G), o(G.outside), band(G.band) {
    assert(G.mask == 511 && o < 11 && G.block >= 24);
    int start = 64 * band;
    for (int i = 0; i < 9; i++) {
      int base = (8 * G.block - 124 + i) * 256 - 16768;
      if (band > 0) {
        raw[i][0] = (11 - base % 11) % 11;
        raw[i][1] = (base + start) % 11;
      }
      if (band < 3) {
        raw[i][2] = (11 - (base + start + 64) % 11) % 11;
        raw[i][3] = (base + 256) % 11;
      }
      vector<int> detail, expected;
      for (int c : G.full[i])
        if (c && c < 11)
          detail.push_back(c);
      for (int k : {1, 2})
        if (raw[i][k])
          expected.push_back(raw[i][k]);
      sort(expected.begin(), expected.end());
      assert(expected == detail);
    }
    Width goals{};
    tryNext(goals, 0);
  }
  void tryNext(Width &goals, int next) {
    if (next == 4) {
      test(goals);
      return;
    }
    int seen = 1;
    for (int i = 0; i < 9; i++)
      if (raw[i][next] <= o)
        seen |= bit(raw[i][next]);
    eachbit(seen, [&](int w) {
      goals[next] = w;
      tryNext(goals, next + 1);
    });
  }
  void test(Width M) {
    Shape s{raw, {}, M};
    auto &w = s.width;
    for (auto &v : w)
      for (int j = 0; j < 4; j++)
        if (v[j] > M[j])
          v[j] = 0;
    bool changed = true;
    while (changed) {
      changed = false;
      Width maxima{};
      if (band > 0 && band < 3)
        for (int i = 0; i < 8; i++)
          if (!w[i][3] || !w[i + 1][0])
            w[i][3] = w[i + 1][0] = 0;
      for (int i = 0; i < 9; i++) {
        int d = 0;
        for (int j = 0; j < 4; j++)
          d = max(d, M[j] - w[i][j]);
        s.loss[i] = d;
        for (int j = 0; j < 4; j++) {
          if (w[i][j] > o - d) {
            w[i][j] = 0;
            changed = true;
          }
          maxima[j] = max(maxima[j], w[i][j]);
        }
      }
      if (maxima != M)
        return;
    }
    for (auto &v : choices)
      if (v.dominates(s))
        return;
    choices.erase(remove_if(choices.begin(), choices.end(),
                            [&](auto &v) { return s.dominates(v); }),
                  choices.end());
    choices.push_back(s);
  }
  void create(const Shape &s, Graph &H) const {
    H = G;
    int steps = 0;
    for (int i = 0; i < 9; i++) {
      for (int j : {1, 2})
        if (raw[i][j] && !s.width[i][j]) {
          auto &v = H.full[i];
          auto it = find(v.begin(), v.end(), raw[i][j]);
          assert(it != v.end());
          *it = 1000;
        }
      sort(H.full[i].begin(), H.full[i].end());
      for (int j : {0, 3})
        if (raw[i][j] && !s.width[i][j]) {
          int k = j == 0 ? 0 : 2;
          int adjacent = i + k - 1;
          if (adjacent >= 0 && adjacent < 9) {
            H.border[i][k].cost = 1000;
            H.border[adjacent][2 - k].cost = 1000;
          } else
            H.border[i][1].cost = 1000;
        }
      steps |= bit(s.loss[i]);
    }
    H.prepare(o);
    eachbit(steps & ~1, [&](int d) {
      Graph temp = H;
      temp.prepare(o - d);
      for (int i = 0; i < 9; i++)
        if (s.loss[i] == d)
          for (int j = 0; j < 4; j++)
            for (int c = 0; c <= H.H; c++)
              H.transfer[i][j][c] = temp.transfer[i][j][c];
    });
  }
};
