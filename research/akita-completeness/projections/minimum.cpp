#include "caps.hpp"

enum class Endpoints { individual, one, two, increment };
constexpr Endpoints cases[] = {Endpoints::individual, Endpoints::one,
                               Endpoints::two, Endpoints::increment};

struct Basis {
  const Graph &g;
  int T, p, a, extra, rank, special;
  Basis(const Graph &g, int T, int p)
      : g(g), T(T), p(p), a(countset(T)), extra(p - g.outside - 7 * a),
        rank(min(p, touching(g, T, Limits(g.H).whole))) {
    int t = (g.H + 20) / 11;
    special = t + 1 + (t + 21) / 10;
  }

  bool fits(Endpoints mode, int duplicates, int fixed = 0, int ordinary = -1,
            int moved = -1) const {
    int u = mode == Endpoints::increment;
    int c = mode == Endpoints::two ? 2 : mode == Endpoints::individual ? 0 : 1;
    int slack = extra + u - 4 * c;
    if (g.e < c || (u && g.e < 2) || slack < 0 || (fixed && slack == 0))
      return false;
    Limits limit(min(g.H, capmax));
    limit.stage[0] = limit.stage[8] = 3;
    limit.first[0] = limit.first[8] = p + a + 5 * u;
    eachbit(g.inside, [&](int i) {
      int bit = 1 << i;
      if (T & bit) {
        if (i == ordinary)
          limit.whole[i] = p + 1;
        if (i == moved) {
          limit.first[i] = p + a + 3;
          limit.stage[i] = 2;
        }
        return;
      }
      limit.stage[i] = 1;
      int local = rank + a;
      limit.first[i] = p + 1;
      if (moved < 0)
        limit.first[i] = min(p + 1, local + (local + omitted(g, T, i)) / 10);
      if (duplicates < 0)
        return;
      if (duplicates & bit)
        limit.first[i] = min(limit.first[i], special);
      else
        limit.whole[i] = p;
      if ((fixed & bit) && g.outside + slack < 8) {
        int labels = 2 * (a + u);
        limit.whole[i] = min(p, labels + (labels + omitted(g, 0, i)) / 10);
      }
    });
    return limit.upper(g) >= p;
  }

  bool possible(int duplicates, int ordinary = -1) const {
    return fits(Endpoints::individual, duplicates, 0, ordinary) ||
           fits(Endpoints::increment, duplicates, 0, ordinary);
  }

  bool survives(int duplicates, int fixed, Endpoints mode) const {
    if (!fits(mode, duplicates, fixed))
      return false;
    int high = 0, movable = 0;
    eachbit(T, [&](int i) {
      if (fits(mode, duplicates, fixed, i))
        return;
      high++;
      if (fits(mode, duplicates, fixed, -1, i))
        movable++;
    });
    int required = high - countset(duplicates);
    if (mode == Endpoints::individual)
      return required < g.e || (required == g.e && movable >= required);
    if (mode == Endpoints::increment)
      return required <= 1;
    return required <= (mode == Endpoints::one ? g.e + 1 : 4);
  }
};

using States = set<pair<int, int>>;
struct Totals {
  int tested = 0, projected = 0, states = 0, partners = 0, final = 0;
  void check(const Graph &g, int a, int p) {
    tested++;
    States active;
    for (int T : g.bases[a]) {
      Basis basis(g, T, p);
      if (!basis.possible(-1))
        continue;
      projected++;
      eachsub(g.inside ^ T, [&](int d) {
        if (basis.possible(d))
          active.emplace(T, d);
      });
    }
    states += int(active.size());
    for (auto state : active) {
      int T = state.first, d = state.second;
      bool compatible = true;
      eachbit(d, [&](int j) {
        bool partner = false;
        eachbit(T, [&](int i) {
          int pairmask = (1 << i) | (1 << j);
          partner |= active.count({T ^ pairmask, d ^ pairmask});
        });
        compatible &= partner;
      });
      if (!compatible)
        continue;
      partners++;
      Basis basis(g, T, p);
      int other = g.inside ^ T ^ d;
      int fixed = other;
      eachbit(T, [&](int i) {
        if (!basis.possible(d, i))
          return;
        eachbit(other, [&](int j) {
          if (active.count({T ^ (1 << i) ^ (1 << j), d}))
            fixed &= ~(1 << j);
        });
      });
      for (auto mode : cases)
        if (basis.survives(d, fixed, mode))
          final++;
    }
  }
};

int main() {
  for (auto profile : {array<int, 3>{8, 1, 1},
                       {8, 1, 2},
                       {8, 1, 3},
                       {8, 1, 4},
                       {8, 2, 1},
                       {8, 2, 2},
                       {8, 2, 3},
                       {9, 2, 1}}) {
    int n = profile[0], e = profile[1], a = profile[2];
    Totals totals;
    for (int live = 1; live < 512; live++) {
      if (countset(live) != n || countset(live & 257) != e)
        continue;
      for (int b = 23; b <= 28; b++)
        for (int band = 0; band < 4; band++) {
          Graph g(live, b, band);
          for (int o = 0; o * (11 - n) <= n * g.k + g.m - 77 * a; o++) {
            g.prepare(o);
            int top = g.top();
            for (int p = 7 * a + o; p <= top; p++)
              totals.check(g, a, p);
          }
        }
    }
    cout << n << ' ' << e << ' ' << a << " profiles " << totals.tested
         << " bases " << totals.projected << " assignments " << totals.states
         << " partners " << totals.partners << " survivors " << totals.final
         << endl;
    if (totals.final)
      return 1;
  }
}
