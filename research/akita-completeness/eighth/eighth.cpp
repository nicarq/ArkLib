#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <thread>
#include <vector>

using Wide = unsigned __int128;
constexpr int radix = 129;
#ifndef THREADS
#define THREADS 10
#endif

void decimal(Wide n) {
  if (n >= 10)
    decimal(n / 10);
  std::cout << int(n % 10);
}

struct Totals {
  uint64_t tuples = 0, steps = 0;
  Wide pair = 0, high = 0;
  void add(const Totals &t) {
    tuples += t.tuples;
    steps += t.steps;
    pair += t.pair;
    high += t.high;
  }
};

template <int D> struct Counter {
  static_assert(D == 4 || D == 6 || D == 8);
  static constexpr int depth = D - 2;
  static constexpr int vertices = 1 << depth;
  int steps[depth] = {};
  uint16_t pair[radix * radix] = {};
  uint16_t high[radix] = {};
  Totals counts;

  void finish() {
    int k = 1, m = 0, base = 0;
    int shift[vertices] = {};
    for (int j = 0; j < depth; j++) {
      int s = steps[j];
      m = (j && steps[j - 1] == s) ? m + 1 : 1;
      k = k * (j + 1) / m;
      if (s && s != 128)
        k *= 2;
      base += s;
      for (int x = 0; x < 1 << j; x++)
        shift[(1 << j) + x] = (shift[x] + s) & 255;
    }
    int carry[256] = {}, digit[16] = {};
    int sum = 0, low = 0;
    for (int x = 0; x < vertices; x++) {
      int s = shift[x];
      int sign = __builtin_parity(unsigned(x)) ? -1 : 1;
      sum += s * sign;
      low += (s & 15) * sign;
      carry[255 - s] += sign;
      digit[15 - (s & 15)] += sign;
    }
    assert(sum % 256 == 0 && low % 16 == 0);
    int16_t grid[512], heights[512];
    sum /= 256;
    low /= 16;
    for (int x = 0; x < 256; x++) {
      heights[x] = heights[256 + x] = sum;
      grid[x] = grid[256 + x] = sum + radix * low;
      sum -= carry[x];
      low -= digit[x & 15];
    }
    unsigned w = 0;
    uint64_t paired = 0, singles = 0;
    const int start = steps[depth - 1];
    for (int z = start; z <= 128; z++) {
      const unsigned weight =
          k * (depth + 1) / (z == start ? m + 1 : 1) * (z && z != 128 ? 2 : 1);
      w += weight;
      const int reflection = (255 - base - z) & 255;
      const int first = (reflection + 1) / 2;
      const bool fixed = !(reflection & 1);
      unsigned p = 0, h = 0;
      int marks[129] = {}, rows[129] = {};
      auto add = [&](int j, int v) {
        const int x = first + j;
        int i = grid[x] - grid[x + z] + (radix * radix - 1) / 2;
        int b = heights[x] - heights[x + z] + radix / 2;
        assert(i >= 0 && i < radix * radix && b >= 0 && b < radix);
        p += v * (2 * pair[i] + v);
        h += v * (2 * high[b] + v);
        pair[i] += v;
        high[b] += v;
        marks[j] = i;
        rows[j] = b;
      };
      add(0, fixed ? 1 : 2);
      for (int j = 1; j < 128; j++)
        add(j, 2);
      if (fixed)
        add(128, 1);
      paired += uint64_t(p) * weight;
      singles += uint64_t(h) * weight;
      for (int j = 0; j < 128 + int(fixed); j++) {
        pair[marks[j]] = 0;
        high[rows[j]] = 0;
      }
    }
    counts.steps += w;
    counts.tuples += 129 - start;
    counts.pair += paired;
    counts.high += singles;
  }

  void visit(int j, int first) {
    if (j == depth)
      return finish();
    for (int s = first; s <= 128; s++) {
      steps[j] = s;
      visit(j + 1, s);
    }
  }
};

template <int D> void run() {
  auto time = std::chrono::steady_clock::now();
  std::vector<std::pair<int, int>> work;
  for (int i = 0; i <= 128; i++)
    for (int j = 0; j <= i; j++)
      work.emplace_back(j, i);
  std::atomic<unsigned> next{};
  std::vector<Counter<D>> counters(THREADS);
  std::vector<std::thread> pool;
  for (int j = 0; j < THREADS; j++)
    pool.emplace_back([&, j] {
      auto &worker = counters[j];
      for (;;) {
        unsigned ix = next++;
        if (ix >= work.size())
          break;
        auto [s, t] = work[ix];
        worker.steps[0] = s;
        worker.steps[1] = t;
        worker.visit(2, t);
      }
    });
  for (auto &p : pool)
    p.join();
  Totals t;
  for (auto &c : counters)
    t.add(c.counts);
  assert(t.steps == uint64_t(1) << (8 * (D - 1)));
  std::cout << D << ' ' << t.tuples << ' ' << t.steps << ' ';
  decimal(t.pair);
  std::cout << ' ';
  decimal(t.high);
  std::cout << std::endl;
  std::cerr << D << " time "
            << std::chrono::duration<double>(std::chrono::steady_clock::now() -
                                             time)
                   .count()
            << std::endl;
}
int main() {
  run<4>();
  run<6>();
  run<8>();
}
