#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>

#ifdef NDEBUG
#error assertions_required
#endif

using Cell = std::array<int8_t, 128>;
using I = int64_t;
constexpr I D = 1 << 16;

using Big = __int128_t;
I up(Big x, Big y) {
  assert(y > 0 && x >= 0);
  return I((x + y - 1) / y);
}
I rootup(I x) {
  I lo = -1, hi = I{1} << 31;
  while (hi - lo > 1) {
    I m = (hi + lo) / 2;
    if (m * m >= x)
      hi = m;
    else
      lo = m;
  }
  return hi;
}
I weighted(std::array<I, 4> e) {
  std::sort(e.begin(), e.end());
  I lo = e[2], hi = e[3];
  while (hi - lo > 1) {
    I m = (lo + hi) / 2;
    I y = 8000000;
    for (int i = 0; i < 3; ++i)
      y += up(1000000 * e[i], m - e[i]);
    if (y <= 1000000 * e[3] / (e[3] - m))
      hi = m;
    else
      lo = m;
  }
  return hi;
}
using RootTable = std::array<std::array<int32_t, 128>, 128>;
RootTable readRoots() {
  std::array<I, 256> root{};
  for (auto &r : root) {
    int64_t x;
    std::cin >> x;
    assert(std::cin && -D <= x && x <= D);
    r = x;
  }
  std::array<std::array<int32_t, 128>, 128> table{};
  for (int k = 0; k < 64; ++k)
    for (int j = 0; j < 128; ++j) {
      int i = (2 * k + 1) * j % 256;
      table[k][j] = root[i];
      table[k + 64][j] = root[(320 - i) % 256];
    }
  return table;
}
std::vector<Cell> readData(const char *path) {
  std::vector<Cell> data(30720);
  std::ifstream in(path, std::ios::binary);
  in.read(reinterpret_cast<char *>(data.data()), 30536 * 128);
  assert(in && in.peek() == std::char_traits<char>::eof());
  return data;
}
