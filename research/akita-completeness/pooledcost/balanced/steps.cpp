#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>

namespace {
using Mass = std::uint64_t;
using Wide = __uint128_t;
constexpr Mass unit = Mass{1} << 60;
constexpr int signs = 372;
constexpr int bound = 16;
constexpr int ceiling = 1664;
constexpr int ring = 2 * bound * bound + 1;
constexpr int stop = 110 * 256;
constexpr int shift = 29;
constexpr Mass scale = Mass{1} << shift;
using Surface = Mass[bound + 1][ring][ceiling + 3 * bound + 2];
alignas(64) Surface upper{}, both{};
std::array<Mass, signs + 1> central{};

Mass crossing(int v, int h, int u) {
  if (h <= u || v <= signs * u * u)
    return unit;
  const int step = h * h - u * u;
  const int heavy = (v - signs * u * u + step - 1) / step;
  if (heavy > signs)
    return unit;
  return (unit + central[heavy] + 1) / 2;
}

Mass roundUp(Mass value, Mass factor) {
  return (Wide{value} * factor + scale - 1) >> shift;
}

Mass oneStep(int h, int t, Mass factor, const Mass *row) {
  return roundUp(row[t - h] + row[t + h], factor);
}

Mass twoSteps(int h, int t, Mass factor, const Mass *row) {
  return roundUp(row[t - 2 * h] + 2 * row[t] + row[t + 2 * h], factor);
}

void update(Surface &table, int h, int v, int last, Mass cap, Mass single,
            Mass pair) {
  auto out = table[h][v % ring] + bound;
  const auto skipped = table[h - 1][v % ring] + bound;
  const int left = v - h * h;
  const int prev = v - 2 * h * h;
  if (left < 0) {
    std::copy_n(skipped + 1, last, out + 1);
  } else {
    const auto rest = table[h][left % ring] + bound;
    for (int t = 1; t <= last; t++)
      out[t] = std::min(cap, std::max(skipped[t], oneStep(h, t, single, rest)));
    if (prev >= 0 && h >= 2) {
      const auto once = table[h - 1][left % ring] + bound;
      const auto twice = table[h][prev % ring] + bound;
      for (int t = h + 1; t <= last; t++) {
        Mass value = std::max({skipped[t], oneStep(h, t, single, once),
                               twoSteps(h, t, pair, twice)});
        out[t] = std::min(out[t], value);
      }
    }
  }
}

void generate(int p) {
  central[0] = unit;
  for (int n = 1; n <= signs; n++) {
    const Mass a = central[n - 1];
    central[n] = n % 2 ? a - a / (n + 1) : a;
  }
  constexpr Mass base = 1000 * 256 * 256;
  std::array<Mass, bound + 1> single{}, pair{};
  for (int h = 1; h <= bound; h++) {
    const Mass weight = base + p * h * h * (256 - h * h);
    single[h] = (scale * base + 2 * weight - 1) / (2 * weight);
    pair[h] = (Wide{scale} * base * base + 4 * weight * weight - 1) /
              (4 * weight * weight);
  }
  int last = 0;
  for (int v = 0; v <= stop; v++) {
    while (last < ceiling && (last + 1) * (last + 1) <= signs * v)
      last++;
    for (int h = 1; h <= bound; h++) {
      const int end = std::min(signs * h, last);
      update(upper, h, v, end, unit / 2, single[h], pair[h]);
      update(both, h, v, end, unit, single[h], pair[h]);
      auto one = upper[h][v % ring] + bound;
      auto two = both[h][v % ring] + bound;
      std::fill(one + end + 1, one + ceiling + 2 * bound + 2, 0);
      std::fill(two + end + 1, two + ceiling + 2 * bound + 2, 0);
      std::fill_n(one + ceiling + 1, 2 * bound + 1, 1);
      std::fill_n(two + ceiling + 1, 2 * bound + 1, 2);
      for (int t = 1; t <= end; t++)
        two[t] = std::min(two[t], one[t] + one[t + 33]);
      for (int u = 0; u < bound; u++) {
        one[-u] = crossing(v, h, u);
        two[-u] = std::min(unit, one[-u] + one[33 - u]);
      }
    }
    auto value = both[bound][v % ring][bound + 496];
    assert(value <= unit);
    std::cout << v << " " << value << "\n";
  }
}
}
int main(int argc, char **argv) {
  assert(argc == 2);
  const int p = std::stoi(argv[1]);
  assert(p >= 0 && p <= 20);
  generate(p);
}
