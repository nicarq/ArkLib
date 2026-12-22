#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <string_view>
#include <thread>
#include <vector>
using u64 = uint64_t;
using i64 = int64_t;
using Wide = unsigned __int128;

constexpr u64 q = (u64(1) << 32) - 99;
constexpr u64 N = u64(1) << 18;
constexpr u64 B = u64(1) << 34;
constexpr unsigned jobs = 8;
using Table = std::array<uint32_t, N / 2>;
Table step, digit, reciprocal;
using ShortTable = std::array<u64, N / 2>;
std::array<i64, 2 * N> sine;

u64 upperRoot(Wide z) {
  u64 a = 0, b = u64(1) << 58;
  assert(Wide(b) * b >= z);
  while (a + 1 < b) {
    u64 m = (a + b) / 2;
    if (Wide(m) * m >= z)
      b = m;
    else
      a = m;
  }
  return b;
}

void shortPlane(unsigned h, bool linear, ShortTable &envelope) {
  unsigned p = 16 * h;
  std::vector<i64> a(p + 99);
  auto f = [h, linear](unsigned k) {
    int x = (k / h) % 16;
    return linear ? x : x * (x - 16);
  };
  for (unsigned k = 0; k < p; k++) {
    a[k] += f(k);
    a[k + 99] -= f(k);
  }
  for (unsigned k = 0; k < 99; k++) {
    a[k] -= f(k);
    a[k + p] += f(k);
  }
  u64 mass = 0, curve = 0;
  for (unsigned k = 0; k < a.size(); k++) {
    mass += std::abs(a[k]);
    curve += k * k * std::abs(a[k]);
  }
  assert(mass <= 2 * 64 * (256 + 99));
  assert(curve <= mass * 354 * 354);
  u64 previous = 0;
  for (unsigned i = 0; i <= N / 2; i++) {
    i64 re = 0, im = 0;
    for (unsigned k = 0; k < a.size(); k++) {
      re += a[k] * sine[(2 * k * i + N / 2) % (2 * N)];
      im += a[k] * sine[(2 * k * i) % (2 * N)];
    }
    u64 x = std::abs(re), y = std::abs(im);
    u64 norm = upperRoot(Wide(x) * x + Wide(y) * y);
    if (i) {
      u64 error = 4 * mass + u64(Wide(10) * curve * B / (N * N)) + 1;
      auto value = (std::max(previous, norm) + error + 127) / 128;
      assert(value < (u64(1) << 45));
      envelope[i - 1] = value;
    }
    previous = norm;
  }
}

struct Worker {
  std::array<Wide, 8> result{};
  u64 size = 0;

  void price(unsigned id, const ShortTable &first, const ShortTable &second) {
    u64 begin = 1 + (q / 2) * id / jobs, end = 1 + (q / 2) * (id + 1) / jobs;
    size = end - begin;
    for (u64 k = begin; k < end; k++) {
      u64 x = k;
      const auto bin = N * k / q;
      const u64 common = step[bin];
      u64 num = first[bin];
      for (unsigned l = 0; l < 8; l++) {
        x = x * 16 % q;
        u64 r = std::min(x, q - x);
        auto slot = N * r / q;
        result[l] += (num * reciprocal[slot] + r - 1) / r;
        num = l == 0 ? second[bin] : common * digit[slot];
      }
    }
  }
};

int main(int argc, char **argv) {
  const bool linear = argc == 2 && std::string_view(argv[1]) == "--linear";
  if (argc != 1 && !linear)
    return 1;
  if (std::fread(sine.data(), sizeof(i64), sine.size(), stdin) != sine.size())
    return 1;
  for (Table *t : {&step, &digit, &reciprocal})
    if (std::fread(t->data(), sizeof(uint32_t), t->size(), stdin) != t->size())
      return 1;
  if (std::fgetc(stdin) != EOF)
    return 1;
  assert(*std::max_element(step.begin(), step.end()) <= 99 * (1 << 14));
  assert(*std::max_element(digit.begin(), digit.end()) <= 64 * (1 << 14));
  assert(*std::max_element(reciprocal.begin(), reciprocal.end()) < (1 << 18));
  static ShortTable first{}, second{};
  shortPlane(1, linear, first);
  shortPlane(16, linear, second);
  std::array<Worker, jobs> workers{};
  std::array<std::thread, jobs> threads;
  for (unsigned i = 0; i < jobs; i++)
    threads[i] = std::thread([&, i] { workers[i].price(i, first, second); });
  for (auto &t : threads)
    t.join();
  for (unsigned j = 0; j < 8; j++) {
    Wide sum = 0;
    u64 count = 0;
    for (const auto &w : workers) {
      count += w.size;
      sum += w.result[j];
    }
    assert(sum < UINT64_MAX && count == q / 2);
    std::cout << j << " " << count << " " << u64(sum) << "\n";
  }
}
