#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <thread>
#include <vector>
using Big = unsigned __int128;
using Array = std::array<int16_t, 512>;
constexpr int lanes = 8;
std::atomic<unsigned> next_pair;
void number(Big n) {
  if (n > 9)
    number(n / 10);
  std::cout << int(n % 10);
}
struct Account {
  Big single = 0;
  Big paired = 0;
  uint64_t sorted = 0;
  uint64_t unsorted = 0;
};
struct Walk {
  Account acc;
  uint16_t pairs[129 * 129] = {}, singles[129] = {};
  Array a[8], b[8];
  int order;

  void fill(int j, int z) {
    for (int i = 0; i < 256; i++) {
      auto x = a[j - 1][i] - a[j - 1][i + z];
      auto y = b[j - 1][i] - b[j - 1][i + z];
      if (j == 3) {
        assert(x % 256 == 0 && y % 16 == 0);
        x /= 256;
        y /= 16;
      }
      a[j][i] = a[j][256 + i] = x;
      b[j][i] = b[j][256 + i] = y;
    }
  }
  void run(int dim, int start, unsigned weight, int repeat) {
    for (int s = start; s <= 128; s++) {
      int r = s == start ? repeat + 1 : 1;
      unsigned cost = weight * dim * (1 + int(s > 0 && s < 128)) / r;
      if (dim < order - 1) {
        fill(dim, s);
        run(dim + 1, s, cost, r);
        continue;
      }
      const auto &v = a[dim - 1], &low = b[dim - 1];
      int rows[256], cols[256];
      for (int k = 0; k < 256; k++) {
        int x = v[k] - v[k + s] + 64, y = low[k] - low[k + s] + 64;
        if (order == 4) {
          x = (x - 64) / 256 + 64;
          y = (y - 64) / 16 + 64;
        }
        rows[k] = x;
        cols[k] = 129 * x + y;
      }
      unsigned both = 0, one = 0;
      for (int k = 0; k < 256; k++) {
        both += pairs[cols[k]]++;
        one += singles[rows[k]]++;
      }
      for (int k = 0; k < 256; k++) {
        pairs[cols[k]] = 0;
        singles[rows[k]] = 0;
      }
      acc.sorted++;
      acc.unsorted += cost;
      acc.paired += uint64_t(cost) * (2 * both + 256);
      acc.single += uint64_t(cost) * (2 * one + 256);
    }
  }
  void begin(int d, std::vector<std::pair<int, int>> &work) {
    order = d;
    for (int x = 0; x < 512; x++) {
      a[0][x] = x % 256;
      b[0][x] = x % 16;
    }
    while (true) {
      unsigned i = next_pair++;
      if (i >= work.size())
        return;
      auto [u, v] = work[i];
      fill(1, u);
      fill(2, v);
      run(3, v,
          (1 + int(u != v)) * (1 + int(u > 0 && u < 128)) *
              (1 + int(v > 0 && v < 128)),
          1 + int(u == v));
    }
  }
};
int main() {
  std::vector<std::pair<int, int>> jobs;
  for (int i = 0; i <= 128; i++)
    for (int j = i; j <= 128; j++)
      jobs.emplace_back(i, j);
  for (int d : {4, 6, 8}) {
    std::vector<Walk> walks(lanes);
    std::vector<std::thread> threads;
    next_pair = 0;
    for (auto &walk : walks)
      threads.emplace_back([&walk, d, &jobs]() { walk.begin(d, jobs); });
    for (auto &t : threads)
      t.join();
    Account result;
    for (auto &walk : walks) {
      auto &a = walk.acc;
      result.sorted += a.sorted;
      result.unsorted += a.unsorted;
      result.single += a.single;
      result.paired += a.paired;
    }
    assert(result.unsorted == uint64_t(1) << (8 * (d - 1)));
    std::cout << d << ' ' << result.sorted << ' ' << result.unsorted << ' ';
    number(result.paired);
    std::cout << ' ';
    number(result.single);
    std::cout << std::endl;
  }
}
