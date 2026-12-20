#include "evidence.hpp"
struct Profile {
  int r = 0, A = 0, M = 0;
  array<int, 9> classes{};
};
void partition(int X, int remaining, vector<int> &classes,
               vector<Profile> &out) {
  if (remaining) {
    int first = remaining & -remaining;
    subs(remaining ^ first, [&](int S) {
      classes.push_back(S | first);
      partition(X, remaining ^ (S | first), classes, out);
      classes.pop_back();
    });
    return;
  }
  int k = classes.size(), active = 0;
  bool single = false, pair = false;
  if (k < 2)
    return;
  for (int U : classes) {
    active |= U;
    single |= number(U) == 1;
    pair |= number(U) == 2 && (U & endpoints);
  }
  if (k <= 6 && single)
    return;
  if (k <= 3 && pair)
    return;
  int top = k >= 7 ? 2 : min(k, number(X));
  for (int r = 2; r <= top; r++) {
    if (r >= 3 && pair)
      continue;
    for (int gone = 0; gone < (1 << k) - 1; gone++) {
      if (r == 2 && number(gone) > 1)
        continue;
      Profile z;
      z.r = r;
      z.A = active;
      for (int i = 0; i < k; i++) {
        if (!(gone >> i & 1))
          z.M |= classes[i];
        bits(classes[i], [&](int j) { z.classes[j] = classes[i]; });
      }
      if (number(z.M & X) >= 3)
        out.push_back(z);
    }
  }
}
vector<Profile> projective(int X) {
  vector<Profile> out;
  vector<int> classes;
  subs(X | endpoints, [&](int rows) {
    if (number(rows & X) >= 3)
      partition(X, rows, classes, out);
  });
  return out;
}
struct X : Refined {
  X(const Strict &c, Model s, int M) : Refined(c, s, M) {}
  bool fixed(int A, int T, int low, int cap) const {
    Caps c, g;
    for (int t = 0; t < 9; t++) {
      int f = 1 << t;
      if (f & A) {
        c[t] = f & low ? p + 1 : 256;
        g[t] = 1;
      } else if (f & T) {
        c[t] = f & low ? p + 1 : p + s.a;
        g[t] = f & low ? 1 : 2;
      } else {
        c[t] = f & endpoints ? s.J : cap;
        g[t] = 3;
      }
    }
    return upper(c, g, low) >= p;
  }
};
struct Rise : Refined {
  const Budget &v, &lo;
  const Profile &z;
  int T;
  Rise(const Strict &c, Model s, int M, const Budget &v, const Budget &lo,
       const Profile &z, int T)
      : Refined(c, s, M), v(v), lo(lo), z(z), T(T) {}
  int remain(int held, const Caps &caps, const Caps &g) const {
    int known = 0, cnt = 0;
    bits(held, [&](int i) {
      if ((z.A >> i & 1) && !(known >> i & 1)) {
        cnt++;
        known |= z.classes[i];
      }
    });
    bool spans = cnt >= z.r;
    int l = 0, h = impossible;
    for (int i = 0; i < 9; i++) {
      if (held >> i & 1) {
        h = impossible;
        continue;
      }
      int key = (i && g[i] > g[i - 1]) | ((i < 8 && g[i] > g[i + 1]) << 1);
      bool active = z.A >> i & 1;
      auto &w = (!active || ((known >> i) & 1))
                    ? lo.mats[i][!active][key][caps[i]]
                : spans ? v.mats[i][0][key][caps[i]]
                        : cost.mats[i][!(z.M >> i & 1)][key][caps[i]];
      int ll = max(l + w[0], h + w[1]), hh = max(l + w[2], h + w[3]);
      l = ll;
      h = hh;
    }
    return l;
  }
  int tryit(const Caps &c, const Caps &g, int stop = 0) const {
    int top = p;
    allPairs(z.M, [&](int i, int j, int S) {
      int r = cost.rank(S);
      if (z.classes[i] == z.classes[j])
        r = min(r, lo.rank(S));
      top = min(top, r + remain(S, c, g));
      if (top < stop)
        return false;
      int stationary = z.A ^ z.M;
      return allPairs(stationary, [&](int u, int w, int other) {
        if (z.classes[u] == z.classes[w])
          top = min(top, r + lo.rank(other) + remain(S | other, c, g));
        return top >= stop;
      });
    });
    return top;
  }
  int count(int A, int low, int x) const {
    Caps c, g;
    for (int t = 0; t < 9; t++) {
      int f = 1 << t;
      if (f & A) {
        c[t] = f & low ? p + 1 : 256;
        g[t] = 1;
      } else if (f & T) {
        c[t] = f & low ? p + 1 : p + s.a;
        g[t] = f & low ? 1 : 2;
      } else {
        bool e = f & endpoints;
        c[t] = e ? s.J : p + 1;
        if (x == 0)
          c[t] = 0;
        else if (!s.mode || !e)
          c[t] = min(c[t], x + (x + cost.b(T, t)) / 10);
        g[t] = 3;
      }
    }
    return tryit(c, g, !x ? 0 : p);
  }
  bool verify(const Dual &d, int low) const {
    if (count(T, 0, 256) < p)
      return false;
    for (int t = d.pairs; t; t &= t - 1) {
      int A = middle ^ pairId[id(t)];
      int r = count(A, low, 0);
      if (count(A, low, r + s.N) < p)
        return false;
    }
    return true;
  }
};
int main(int argc, char **argv) {
  assert(argc == 2);
  int variant = atoi(argv[1]);
  assert(variant >= 0 && variant <= 2);
  initpos();
  vector<Dual> list;
  generate_duals(1, {}, list);
  map<int, map<int, vector<Profile>>> profiles;
  for (int j = 1; j <= 7; j++) {
    int T = middle ^ (1 << j);
    for (auto &z : projective(T))
      if (z.r >= 2 && (variant || !(z.A & endpoints)))
        profiles[T][z.M & T].push_back(z);
  }
  auto rows = input6();
  sort(rows.begin(), rows.end(), [](auto &a, auto &b) {
    return tie(a.mode, a.b, a.k, a.p, a.loop) <
           tie(b.mode, b.b, b.k, b.p, b.loop);
  });
  int n = 0;
  long long counts[2][8]{};
  while (n < int(rows.size())) {
    auto first = rows[n];
    int end = n + 1;
    while (end < int(rows.size()) &&
           tie(rows[end].mode, rows[end].b, rows[end].k, rows[end].p,
               rows[end].loop) ==
               tie(first.mode, first.b, first.k, first.p, first.loop))
      end++;
    if (!first.loop || (!first.mode && variant != 2)) {
      n = end;
      continue;
    }
    int T = middle ^ first.loop, mask = T | (variant ? endpoints : 0);
    Shape K(first.b, first.k, whole, true), V(first.b, first.k, mask, true);
    Site site(K), small(V);
    Model s(5, 6, first.mode, first.p);
    Strict cost(site, first.p, s.q);
    int q = first.p - 43 - 4 * (variant == 1);
    Budget v(small, first.p, q);
    vector<Budget> sub;
    sub.reserve(3);
    for (int r = 2; r <= 3; r++)
      sub.emplace_back(small, first.p, max(1, q - r + 1));
    for (; n < end; n++) {
      auto r = rows[n];
      if (!(r.E & r.loop))
        continue;
      auto &d = list[r.index];
      auto &ct = counts[r.mode];
      ct[0]++;
      assert(number(r.loop) == 1);
      int N = d.neigh[id(r.loop)], marks = r.col & ~r.L;
      assert(N & ~r.L);
      if (variant == 2) {
        bool reduced = true;
        X f(cost, s, r.M);
        bits(d.pairs, [&](int u) {
          int A = middle ^ pairId[u];
          if (!f.fixed(A, T, r.L, 1))
            reduced = false;
        });
        assert(!reduced);
      }
      bool any = false;
      for (auto &z : profiles[T][r.M]) {
        if (z.r > q)
          continue;
        assert(z.r <= 3);
        ct[1]++;
        Rise t(cost, s, r.M, v, sub[z.r - 2], z, T);
        if (!t.verify(d, r.L))
          continue;
        ct[2]++;
        any = true;
        if (variant == 2 && r.mode) {
          assert(number(marks) == 3 || (number(N) >= 3 && marks) ||
                 (N == T && r.L == r.loop));
          if (!marks)
            ct[5]++;
          else
            ct[6]++;
          continue;
        }
        assert(variant != 0 && z.r == 3);
        set<int> groups;
        for (int a : z.classes)
          if (a)
            groups.insert(a);
        assert(groups.size() == 3);
        bool unique = false;
        for (int a : groups)
          if (number(a & N) == 1)
            unique = true;
        if (unique) {
          ct[3]++;
          continue;
        }
        assert(r.mode == 1 && number(marks) == 3);
        int Y = z.classes[0];
        assert((Y & endpoints) == endpoints && number(Y) == 3 && (Y & marks));
        ct[4]++;
      }
      if (any)
        ct[7]++;
    }
  }
  for (int i = 0; i < 2; i++) {
    cout << variant << " " << i;
    for (auto j : counts[i])
      cout << " " << j;
    cout << endl;
  }
}
