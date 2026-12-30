#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

namespace {
constexpr int cells = 128;
constexpr int width = 128;
using Path = std::array<int, cells>;
using Basis = std::vector<Path>;
using Group = std::array<Basis, width>;

int square(int offset) {
  int digit = ((offset + 136) / 16) % 16 - 8;
  return digit * digit;
}

int maximum(const Basis &a, const Basis &b) {
  int best = -cells * 85 * 85;
  for (const auto &x : a)
    for (const auto &y : b)
      best = std::max(best, std::inner_product(x.begin(), x.end(), y.begin(), 0));
  return best;
}

int weight(int i) { return i % 4 == 0 ? 1 : 2; }

int64_t bound(const Group &group) {
  int64_t sum = 0;
  for (int i = 0; i < width; ++i)
    for (int j = 0; j <= i; ++j)
      sum += (i == j ? 1 : 2) * weight(i) * weight(j) *
             maximum(group[i], group[j]);
  return sum;
}

void coarsen(Group &group) {
  for (auto &rows : group) {
    for (size_t j = 0; j < rows.size() / 2; ++j)
      for (int k = 0; k < cells; ++k)
        rows[j][k] = std::max(rows[2 * j][k], rows[2 * j + 1][k]);
    rows.resize(rows.size() / 2);
  }
}
}

int main() {
  std::array<int64_t, 6> totals{};
  for (int a = 0; a < 4; ++a) {
    Group group;
    Path caps{};
    for (int i = 0; i < width; ++i) {
      auto &basis = group[i];
      basis.resize(32);
      for (int k = 0; k < cells; ++k) {
        int u, v;
        if (!(std::cin >> u >> v) || u < 0 || v < 0 || u >= 256 || v >= 256)
          return 1;
        int peak = 0;
        for (int j = 0; j < 32; ++j) {
          int best = 0;
          for (int d = 8 * j; d < 8 * j + 8; ++d)
            best = std::max(best, square(u + d) + square(v + d));
          basis[j][k] = best - 43;
          peak = std::max(peak, best);
        }
        caps[k] += weight(i) * peak;
      }
    }
    for (int v : caps)
      std::cout << v << ' ';
    std::cout << '\n';
    for (auto &total : totals) {
      total += bound(group);
      coarsen(group);
    }
  }
  for (auto v : totals)
    std::cout << v << '\n';
}
