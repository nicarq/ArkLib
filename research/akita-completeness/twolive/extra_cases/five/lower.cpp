#include "evidence.hpp"
struct Opp : Refined {
  Opp(const Strict &c, Model s, int M) : Refined(c, s, M) {}
  int bound4(int A, int T, int low, int x, int target) const {
    Caps c, g;
    for (int i = 0; i < 9; i++) {
      int f = 1 << i;
      if (A & f) {
        c[i] = low & f ? p + 1 : 256;
        g[i] = 1;
      } else if (T & f) {
        c[i] = low & f ? p + 1 : p + s.a;
        g[i] = low & f ? 1 : 2;
      } else {
        c[i] = f & endpoints ? (f == target ? p + 1 : s.J) : p + s.a;
        if (x == 0)
          c[i] = 0;
        else if ((f & middle) || f == target || !s.mode)
          c[i] = min(c[i], x + (x + cost.b(T, i)) / 10);
        g[i] = 3;
      }
    }
    int top = p;
    allPairs(M, [&](int, int, int S) {
      top = min(top, cost.rank(S) + cost.upper(S, c, g, Z));
      return true;
    });
    bits(M & low, [&](int j) {
      if (g[j] == 1)
        top = min(top, cost.single(j, c, g, Z));
    });
    return top;
  }
  bool pass(int A, int T, int low, int target) const {
    int r = bound4(A, T, low, 0, target);
    return bound4(A, T, low, r + s.N, target) >= p;
  }
};
int main() {
  int count[5][4]{};
  string line;
  while (getline(cin, line)) {
    stringstream f(line);
    int m, b, k, p, D, O, index, E, L, C, z, P, a, M, F, target, U, inactive;
    f >> m >> b >> k >> p >> D >> O >> index >> E >> L >> C >> z >> P >> a >>
        M >> F >> target >> U >> inactive;
    Shape K(b, k, whole, true);
    Site site(K);
    Model s(a, 6, m, p);
    Strict cost(site, p, s.q);
    Opp t(cost, s, M);
    count[a][0]++;
    int all = 0;
    for (int e : {0, 1, 256}) {
      if ((e == 0) != (!m))
        continue;
      int total = 0, passed = 0, un = 0, common = middle;
      for (int A = 2; A <= middle; A += 2)
        if (number(A) == a) {
          if (A & inactive)
            continue;
          if (U && number(A & U) != 1)
            continue;
          total++;
          bool ok = !!(A & M);
          bits(F, [&](int j) {
            if (!(A >> j & 1) && !t.pass(A, middle ^ (1 << j), L, e))
              ok = false;
          });
          if (ok) {
            un |= A;
            common &= A;
            passed++;
          }
        }
      count[a][1] += total;
      count[a][2] += passed;
      assert(total);
      if (a == 4 ? passed == total : un == (middle ^ L) && !common)
        all++;
    }
    if (all)
      count[a][3]++;
  }
  for (int a : {3, 4}) {
    cout << a;
    for (int x : count[a])
      cout << " " << x;
    cout << "\n";
    assert(!count[a][3]);
  }
}
