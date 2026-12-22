#include <array>
#include <cassert>
#include <iostream>
#include <utility>
#include <vector>
using LL = long long;
using I = __int128_t;
LL grid[2][3456], p[4][14337];
constexpr LL m[] = {5, 4, 5, 5}, bits[] = {0, 224, 224, 0};
constexpr int nm = 7, slope[] = {2, 3, 4, 5, 6, 7, 8};
constexpr int STEP = 64;
constexpr LL DEN = 50000000000LL;
int main() {
#ifdef NDEBUG
  return 3;
#endif
  std::ios_base::sync_with_stdio(false);
  for (auto &r : grid)
    for (auto &a : r)
      std::cin >> a;
  for (auto &r : p)
    for (auto &a : r)
      std::cin >> a;
  int h, c, l, r, u, n;
  while (std::cin >> h >> c >> l >> r >> u >> n) {
    std::vector<std::pair<LL, int>> atoms(n);
    LL total = 0;
    for (auto &[w, e] : atoms) {
      std::cin >> w >> e;
      total += w;
      assert(w > 0 && e <= 86016);
    }
    assert(total == 1000000000);
    LL peak[nm][4]{};
    for (auto &row : peak)
      for (auto &fee : row)
        fee = -1000000000000000000LL;
    for (int band = 0; band < 4; band++) {
      auto price = [&](int ix) {
        int b = bits[band] + m[band] - 1 + m[band] * ix;
        I whole = 0;
        for (auto [w, e] : atoms) {
          int i = (b + e) / 50, j = (b + e) % 50;
          assert(i >= 0 && i + 1 < 3456);
          whole += I(w) * ((50 - j) * grid[band / 2][i] + j * grid[band / 2][i + 1]);
        }
        return static_cast<LL>((whole + DEN - 1) / DEN);
      };
      LL start = price(0);
      for (int i = 0; i < 14336; i += STEP) {
        LL end = price(i + STEP), value = start * STEP;
        for (int j = i; j < std::min(i + STEP + int(i + STEP == 14336), 14337); j++) {
          LL fee = (p[band][j] - 1) * m[band] * STEP;
          for (int x = 0; x < nm; x++)
            peak[x][band] = std::max(peak[x][band], value - slope[x] * fee);
          value += end - start;
        }
        start = end;
      }
    }
    for (int s = 0; s < nm; s++) {
      std::cout << h << " " << c << " " << l << " " << r << " " << u << " " << slope[s];
      for (int j = 0; j < 4; j++)
        std::cout << " " << (peak[s][j] + (peak[s][j] > 0 ? STEP - 1 : 0)) / STEP;
      std::cout << "\n";
    }
  }
}
