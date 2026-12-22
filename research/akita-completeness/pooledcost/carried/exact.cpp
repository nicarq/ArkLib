#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
using I = long long;
using U = std::array<int, 4>;
constexpr I R = 100000, W = 100000;
constexpr int M = 4;
struct Harmonic {
  U k;
  I w;
};
struct Pair {
  int hi, lo;
  I val;
};
struct Z {
  I c, s;
};
I C[256], S[256];
Pair data[129][129];
int square(int x) {
  int m = ((x + 2056) / 16 + 8) % 16 - 8;
  return m * m;
}
I pos(I v) { return std::max<I>(0, v); }
int main() {
#ifdef NDEBUG
  return 4;
#endif
  for (auto &v : C) {
    std::cin >> v;
    assert(std::abs(v) <= R);
  }
  for (int j = 0; j < 256; j++)
    S[j] = C[(64 - j) & 255];
  int n;
  std::cin >> n;
  std::vector<U> modes(n);
  for (auto &k : modes)
    for (int &v : k) {
      std::cin >> v;
      assert(std::abs(v) <= M);
    }
  int t;
  while (std::cin >> t) {
    I mu[32]{}, sum = 0, L = 0;
    for (I &v : mu) {
      std::cin >> v;
      assert(v >= 0);
      sum += v;
    }
    assert(sum < 30000000);
    std::vector<Harmonic> H;
    for (auto k : modes) {
      I v;
      std::cin >> v;
      if (!v)
        continue;
      L += std::abs(v);
      for (int i = 0; i < 8; i++) {
        U a = k;
        if (a[3] < 0)
          for (auto &x : a)
            x = -x;
        H.push_back({a, v});
        k = {k[1], k[2], k[3], -k[0]};
        if (i == 3)
          std::reverse(k.begin(), k.end());
      }
    }
    assert(L < 20000000 && std::cin);
    for (int i = 0; i <= 128; i++)
      for (int j = 0; j <= 128; j++) {
        Pair z{square(i) + square(j), square(-i) + square(-j), 0};
        for (int h = 0; h < 32; h++)
          z.val += 2 * R * mu[h] * (pos(z.hi - 4 * h) + pos(z.lo - 4 * h));
        data[i][j] = z;
      }
    I best = -1000000000000000000LL;
    U arg{};
    for (int a = 0; a <= 128; a++)
      for (int b = -a; b <= a; b++) {
        Z T[2 * M + 1][M + 1]{};
        for (auto &z : H) {
          int ix = (a * z.k[0] + b * z.k[1]) & 255;
          auto &h = T[M + z.k[2]][z.k[3]];
          h.c += z.w * C[ix];
          h.s += z.w * S[ix];
        }
        const Pair *pq = data[std::abs(b)];
        for (int c = -a; c <= a; c++) {
          auto p = data[a][std::abs(c)];
          Z z[M + 1]{};
          for (int j = -M; j <= M; j++) {
            int u = (j * c) & 255;
            for (int k = 0; k <= M; k++) {
              auto w = T[j + M][k];
              z[k].c += w.c * C[u] - w.s * S[u];
              z[k].s += w.c * S[u] + w.s * C[u];
            }
          }
          for (auto &y : z) {
            y.c /= R * R;
            y.s /= R * R;
          }
          I base = p.val + z[0].c * R;
          for (int d = -b; d <= a; d++) {
            auto q = pq[std::abs(d)];
            I val =
                2 * W * R * (pos(p.hi + q.hi - 2 * t) + pos(p.lo + q.lo - 2 * t)) - base - q.val;
            for (int k = 1; k <= M; k++) {
              int x = (d * k) & 255;
              val -= z[k].c * C[x] - z[k].s * S[x];
            }
            if (val > best) {
              best = val;
              arg = {a, b, c, d};
            }
          }
        }
      }
    I err = 96 * L + 9 * R;
    std::cout << t << " " << best << " " << err;
    for (auto x : arg)
      std::cout << " " << x;
    std::cout << std::endl;
  }
}
