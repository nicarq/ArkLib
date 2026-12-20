#include <array>
#include <atomic>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <thread>
#include <vector>

using Natural = unsigned __int128;
constexpr int threshold = 7;
constexpr int alphabet = 256;
constexpr int half = alphabet / 2;
constexpr int jobs = 8;

struct Totals {
  Natural ordinary = 0, lifted = 0, rejected = 0;
  uint64_t all = 0, positive = 0, tuples = 0;
  void add(const Totals &other) {
    ordinary += other.ordinary;
    lifted += other.lifted;
    rejected += other.rejected;
    all += other.all;
    positive += other.positive;
    tuples += other.tuples;
  }
};

void decimal(Natural v) {
  if (v >= 10)
    decimal(v / 10);
  std::cout << int(v % 10);
}

constexpr auto coefficients() {
  std::array<std::array<int, 8>, 8> a{};
  for (int j = 0; j < 8; ++j) {
    a[j][0] = 1;
    for (int k = 1; k <= j; ++k)
      a[j][k] = a[j - 1][k] + a[j - 1][k - 1];
  }
  return a;
}
constexpr auto binom = coefficients();

template <unsigned D> struct Faces {
  static_assert(D >= 3 && D <= 7);
  static constexpr int length = 1 << (D - 1);
  std::array<int, D - 1> steps{};
  Totals totals;

  void count() {
    int repetitions = 1, signs = 1, same = 0;
    for (unsigned j = 0; j < D - 1; ++j) {
      if (steps[j] && steps[j] != half)
        signs *= 2;
      same = (j && steps[j] == steps[j - 1]) ? same + 1 : 1;
      repetitions = repetitions * int(j + 1) / same;
    }
    const bool positive = steps.back() < half;
    totals.tuples++;
    totals.all += repetitions * signs;
    if (positive)
      totals.positive += repetitions;

    int shift[length] = {};
    for (unsigned j = 0; j < D - 1; ++j)
      for (int k = 0; k < (1 << j); ++k)
        shift[k + (1 << j)] = (shift[k] + steps[j]) & 255;
    int jump[alphabet] = {}, digit[16] = {};
    int pos[alphabet] = {}, neg[alphabet] = {};
    int high = 0, low = 0;
    for (int k = 0; k < length; ++k) {
      int j = __builtin_popcount(unsigned(k));
      int e = (j & 1) ? -1 : 1;
      int x = shift[k];
      high += e * x;
      low += e * (x & 15);
      jump[255 - x] += e;
      digit[15 - (x & 15)] += e;
      auto &changes = e > 0 ? pos : neg;
      for (int l = 0; l < j; ++l)
        ++changes[(255 - x - l) & 255];
    }
    assert(high % 256 == 0 && low % 16 == 0);
    high = high / 256 + length / 2;
    low = low / 16 + length / 2;

    uint16_t cell[length + 1][length + 1] = {};
    int lift[length + 2 * threshold + 1] = {};
    int valid = 0;
    int exact = 0;
    for (int x = 0; x < alphabet; x++) {
      exact += 2 * cell[high][low] + 1;
      ++cell[high][low];
      int m = pos[x] + neg[x];
      if (m <= threshold) {
        ++valid;
        int i = high + threshold + neg[x];
        for (int j = 0; j <= m; ++j)
          lift[i - j] += binom[m][j];
      }
      high -= jump[x];
      low -= digit[x & 15];
    }
    totals.ordinary += Natural(repetitions) * signs * exact;
    if (positive) {
      uint64_t hits = 0;
      for (auto n : lift)
        hits += uint64_t(n) * n;
      totals.lifted += Natural(repetitions) * hits;
      totals.rejected +=
          Natural(repetitions) * (alphabet * alphabet - valid * valid);
    }
  }

  void visit(unsigned j, int begin) {
    if (j == D - 1) {
      count();
      return;
    }
    for (int step = begin; step <= half; ++step) {
      steps[j] = step;
      visit(j + 1, step);
    }
  }
};

template <unsigned D> void measure() {
  std::vector<std::pair<int, int>> tasks;
  for (int left = 0; left <= half; ++left)
    for (int right = left; right <= half; ++right)
      tasks.emplace_back(left, right);
  std::atomic<unsigned> next{};
  std::array<Faces<D>, jobs> workers{};
  std::array<std::thread, jobs> threads;
  for (int id = 0; id < jobs; ++id) {
    threads[id] = std::thread([&, id] {
      auto &worker = workers[id];
      for (;;) {
        auto p = next.fetch_add(1, std::memory_order_relaxed);
        if (p >= tasks.size())
          return;
        auto [left, right] = tasks[p];
        worker.steps[0] = left;
        worker.steps[1] = right;
        worker.visit(2, right);
      }
    });
  }
  for (auto &thread : threads)
    thread.join();
  Totals t;
  for (const auto &worker : workers)
    t.add(worker.totals);
  assert(t.all == uint64_t(1) << (8 * (D - 1)));
  assert(t.positive == uint64_t(1) << (7 * (D - 1)));
  std::cout << D << ' ' << t.tuples << ' ' << t.all << ' ' << t.positive << ' ';
  decimal(t.ordinary);
  std::cout << ' ';
  decimal(t.lifted);
  std::cout << ' ';
  decimal(t.rejected);
  std::cout << std::endl;
}

int main() {
  measure<3>();
  measure<4>();
  measure<5>();
  measure<6>();
  measure<7>();
}
