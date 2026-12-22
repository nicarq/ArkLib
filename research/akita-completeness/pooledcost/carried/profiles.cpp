#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <numeric>
using I = long long;
using L = __int128_t;
using Key = std::array<int, 6>;
constexpr int CUT = 300000;
I R, C[256], F[128], lo[CUT + 1], hi[CUT + 1];
I best[2]{};
int count[2]{};
Key at[2];
void test(int ns, int np, int rem, int x, int a, int b, int t) {
  I e = ns * x * x + np * (a * a + b * b) + rem * t * t;
  if (e == 0)
    return;
  int type = x == 0 && a == 0;
  count[type]++;
  I rate[128]{};
  for (int k = 2; k < 128; k++) {
    auto g = [=](int t) { return C[(t * k) & 255]; };
    I total = ns * g(x) + np * (g(a) + g(b)) + rem * g(t);
    I val = std::max<I>(0, 126 * (R - 1) - std::abs(total));
    rate[k] = I((L(1850000000) * val) / (L(e) * R));
  }
  for (int u = 14000;; u += 500) {
    int q = u >= 120000 ? CUT : ((u + 500 + 3764) * 77 + 99) / 100;
    L z = F[1] * L(lo[q]);
    for (int k = 2; k < 128; k++) {
      if (F[k] == 0)
        continue;
      int j = std::min<I>(CUT, rate[k] * u / 1000000);
      z += L(F[k]) * hi[j];
    }
    I value = F[0] + (z + R - 1) / R;
    if (value > best[type]) {
      best[type] = value;
      at[type] = {ns, x, a, b, t, u};
    }
    if (u >= 120000)
      break;
  }
}
int main() {
#ifdef NDEBUG
  return 4;
#endif
  I q, v;
  std::cin >> R >> q >> v;
  assert(R == 100000000000000LL);
  for (I &a : C) {
    std::cin >> a;
    assert(std::abs(a) <= R);
  }
  for (int t = 0; t <= 16; t += 4) {
    count[0] = count[1] = 0;
    best[0] = best[1] = 0;
    for (I &a : F) {
      std::cin >> a;
      assert(std::abs(a) < 100 * R);
    }
    assert(std::cin && F[1] < 0);
    hi[0] = lo[0] = R;
    for (int k = 1; k <= CUT; k++) {
      hi[k] = (L(v) * hi[k - 1] + R - 1) / R;
      lo[k] = L(q) * lo[k - 1] / R;
    }
    lo[CUT] = 0;
    for (int r = 0; r < 3; r++)
      for (int x = 0; x <= 8; x++)
        for (int a = 0; a <= 16; a++)
          for (int b = a % 2; b <= std::min(a, 16 - a); b += 2)
            for (int t = 0; t <= (r ? 16 : 0); t++)
              test(30 + r, 48 - r, r, x, a, b, t);
    for (int h = 0; h <= 1; h++) {
      std::cout << t << " " << h << " " << count[h] << " " << best[h];
      for (int x : at[h])
        std::cout << " " << x;
      std::cout << "\n";
    }
  }
}
