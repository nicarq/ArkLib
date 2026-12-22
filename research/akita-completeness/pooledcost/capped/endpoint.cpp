#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <utility>
#include <vector>
using LL = long long;
using I = __int128_t;
LL grid[2][3456], p[4][14337];
constexpr LL m[] = {5, 4, 5, 5}, bits[] = {0, 224, 224, 0};
constexpr LL STEP = 64, CAP = 14336, DIV = 16;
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
  int nf, ns;
  std::cin >> nf;
  std::vector<LL> fees(nf);
  for (auto &v : fees)
    std::cin >> v;
  assert(fees[0] == 0);
  std::cin >> ns;
  std::vector<LL> slopes(ns);
  for (auto &v : slopes)
    std::cin >> v;
  int l, t, u, branch, n;
  while (std::cin >> l >> t >> u >> branch >> n) {
    std::vector<std::pair<LL, int>> atoms(n);
    LL total = 0;
    for (auto &[w, e] : atoms) {
      std::cin >> w >> e;
      total += w;
      assert(w > 0 && e <= 86016 - (branch ? CAP : 0));
    }
    assert(total == 1000000000);
    int size = branch ? nf : 1;
    std::vector<std::array<LL, 4>> peak(size * ns);
    for (auto &row : peak)
      row.fill(-1000000000000000000LL);
    for (int band = 0; band < 4; band++) {
      std::vector<LL> start(size);
      std::vector<I> cost(size);
      auto quote = [&](int energy) {
        int i = energy / 50, j = energy % 50;
        assert(i >= 0 && i + 1 < 3456);
        return (50 - j) * grid[band / 2][i] + j * grid[band / 2][i + 1];
      };
      for (int upper = 0; upper <= 14336; upper += STEP) {
        std::fill(cost.begin(), cost.end(), 0);
        int offset = bits[band] + m[band] - 1 + m[band] * upper;
        for (auto [w, e] : atoms) {
          auto base = quote(offset + e),
               top = branch ? quote(offset + e + CAP) : base;
          for (int k = 0; k < size; k++)
            cost[k] += I(w) * std::max(base, top - 50 * fees[k] * CAP);
        }
        for (int k = 0; k < size; k++) {
          LL end = (cost[k] + DEN - 1) / DEN;
          if (upper) {
            int i = upper - STEP;
            LL v = start[k] * STEP;
            for (int j = i; j < upper + int(upper == 14336); j++) {
              LL bill = (p[band][j] - 1) * m[band] * STEP;
              for (int s = 0; s < ns; s++) {
                auto &best = peak[k * ns + s][band];
                best = std::max(best, v * DIV - slopes[s] * bill);
              }
              v += end - start[k];
            }
          }
          start[k] = end;
        }
      }
    }
    for (int k = 0; k < size; k++)
      for (int s = 0; s < ns; s++) {
        std::cout << l << " " << t << " " << u << " " << slopes[s] << " "
                  << fees[k];
        for (LL q : peak[k * ns + s])
          std::cout << " " << (q + (q > 0 ? STEP * DIV - 1 : 0)) / (STEP * DIV);
        std::cout << "\n";
      }
  }
}
