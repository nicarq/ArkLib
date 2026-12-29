#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <thread>
#include <vector>

using U = unsigned long long;
using Z = long long;
constexpr U p = (1ULL << 32) - 99;
constexpr U G = 1 << 20;
constexpr U M = 1 << 11;
constexpr U bins = 16;
constexpr U size = 6000 * bins;
struct Histogram {
  std::array<U, size> middle{}, upper{};
};
static U table[M / 2 + 1][64];
static U corrections[4];

U digits(U x) {
  U sum = 0;
  for (int i = 0; i < 5; i++) {
    x += 32;
    Z r = static_cast<Z>(x % 64) - 32;
    sum += r * r;
    x >>= 6;
  }
  return sum;
}

U middle(U y, U a) {
  U d = digits(y);
  if (!a)
    return d * bins;
  U t = digits(y - p) + 1340;
  assert(t >= d);
  return d * bins + (a * (t - d) * bins) / (2 * p);
}

U digit_upper(U x, U b) {
  U t = x % p;
  U z = ((std::min(t, p - t) << 26) / p) + b;
  return z * z;
}

void count(Histogram &h, U low, U high) {
  for (U y = low; y < high; y++) {
    U a = y * 64 <= 31 * p ? 0 : y * 64 - 31 * p;
    U m = middle(y, a);
    U d = digits(-y);
    U n = d * bins;
    if (a) {
      U t = digits(p - y) + 1340;
      assert(t >= d);
      n += (a * (t - d) * bins) / (2 * p);
    }
    U j = (y * M) / p;
    U v = (y * M) % p;
    U u = ((p - v) * table[j][y % 64] + v * table[j + 1][y % 64]) / p;
    U z = u * G + digit_upper(y << 20, corrections[0]) +
          digit_upper(y << 14, corrections[1]) +
          digit_upper(y << 8, corrections[2]) +
          digit_upper(y << 2, corrections[3]);
    U r = z / (G * G / bins);
    assert(m < size && n < size && r < size);
    h.middle[m]++;
    h.middle[n] += y != 0;
    h.upper[r] += 1 + (y != 0);
  }
}

int main() {
  for (U &c : corrections) {
    if (std::scanf("%llu", &c) != 1 || c > 2 * G)
      return 1;
  }
  for (auto &row : table)
    for (U &x : row)
      if (std::scanf("%llu", &x) != 1 || x >= 1600 * G)
        return 1;
  constexpr U jobs = 6;
  std::vector<Histogram> result(jobs);
  std::vector<std::thread> threads;
  for (U k = 0; k < jobs; k++)
    threads.emplace_back(count, std::ref(result[k]), (p / 2 + 1) * k / jobs,
                         (p / 2 + 1) * (k + 1) / jobs);
  for (auto &worker : threads)
    worker.join();
  for (U k = 0; k < size; k++) {
    U x = 0, y = 0;
    for (const auto &h : result) {
      x += h.middle[k];
      y += h.upper[k];
    }
    if (x || y)
      std::printf("%u %llu %llu\n", static_cast<unsigned>(k), x, y);
  }
}
