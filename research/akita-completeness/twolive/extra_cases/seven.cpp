#include "limits.hpp"
struct Seven {
  const Budget &cost;
  int a, mode, p, J;
  Seven(const Budget &cost, int a, int mode)
      : cost(cost), a(a), mode(mode), p(cost.p),
        J(p + array<int, 4>{a >= 5 ? 1 : a, a, a + 5, a + 1}[mode]) {}
  int maximum(int M, int A, int low, int x, int held = 0) const {
    Caps c, g;
    for (int i = 0; i < 9; i++) {
      int f = 1 << i;
      if (f & endpoints) {
        c[i] = !x ? 0 : min(J, x + (x + cost.b(middle, i)) / 10);
        g[i] = 3;
      } else {
        c[i] = f & low ? p + 1 : f & A ? 256 : p + a;
        g[i] = f & A ? 1 : 2;
      }
    }
    int best = cost.p;
    allPairs(M, [&](int, int, int S) {
      best = min(best, cost.rank(S) + (held ? 5 : 0) +
                           cost.upper(S | held, c, g, middle ^ M));
      return true;
    });
    return best;
  }
  bool fits(int M, int A, int low = 0) const {
    int x = 256;
    if (mode == 0) {
      int r = maximum(M, A, low, 0);
      x = r + (a >= 5 ? 8 - a : 7);
    }
    return maximum(M, A, low, x) >= p;
  }
};
int main() {
  for (int mode = 0; mode < 4; mode++)
    for (int a = 2; a <= 6; a++) {
      int tested = 0, basic = 0, narrow = 0, tails = 0, checks = 0;
      int d = 56 + array<int, 4>{0, 4, 3, 7}[mode] - a;
      for (int b = 23; b <= 28; b++)
        for (int k = 0; k <= 3; k++) {
          Shape K(b, k, whole, true);
          Site site(K);
          for (int p = d + 1; p <= 211; p++) {
            Budget cost(site, p, p - d);
            Seven t(cost, a, mode);
            Caps caps, groups;
            for (int i = 0; i < 9; i++) {
              caps[i] = i && i != 8 ? 256 : t.J;
              groups[i] = i && i != 8 ? 1 : 2;
            }
            for (int M = 2; M <= middle; M += 2) {
              if (number(M) < 3)
                continue;
              tested++;
              if (!allPairs(M, [&](int, int, int S) {
                    return cost.rank(S) + cost.upper(S, caps, groups) >= p;
                  }))
                continue;
              basic++;
              if (t.maximum(M, middle, 0, 256) < p)
                continue;
              narrow++;
              int roots = 0;
              vector<int> bases;
              for (int A = 2; A <= middle; A += 2)
                if (number(A) == a && (A & M) && t.fits(M, A)) {
                  roots |= A;
                  bases.push_back(A);
                }
              if ((roots & M) != M)
                continue;
              tails++;
              cout << "tail " << mode << " " << a << " " << b << " " << k << " "
                   << p << " " << M;
              for (int A : bases)
                cout << " " << A;
              cout << endl;
              if (mode == 2) {
                assert(t.maximum(M, middle, 0, 256, endpoints) < p);
              } else {
                assert(!mode && a == 6 && number(M) == 3);
                for (int A : bases)
                  assert(((middle ^ A) & M) != 0);
                for (int low = 2; low <= middle; low += 2)
                  if (number(low) == 2 && !(low & M))
                    for (int A : bases) {
                      checks++;
                      assert(!t.fits(M, A, low));
                    }
              }
            }
          }
        }
      cout << "count " << mode << " " << a << " " << tested << " " << basic
           << " " << narrow << " " << tails << " " << checks << endl;
    }
}
