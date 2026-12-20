#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <thread>
#include <vector>

namespace {
using Word = uint64_t;
using Wide = __uint128_t;
constexpr Word q = (Word{1} << 32) - 99;
constexpr Word sigma = 983270775;
constexpr unsigned workers = 5;
constexpr Word scale = Word{1} << 24;
constexpr Word limit = scale * scale * 361 / 10000;
struct Mat {
  Word a, b, c, d;
};
std::array<Mat, 65536> table;
Mat product(Mat l, Mat r) {
  return {l.a * r.a + l.b * r.c, l.a * r.b + l.b * r.d, l.c * r.a + l.d * r.c,
          l.c * r.b + l.d * r.d};
}
Word square(int x) { return x * x; }
Word mass(Word x) {
  auto a = table[x & 65535], b = table[x >> 16];
  auto c = table[(x + 99) & 65535], d = table[(x + 99) >> 16];
  Wide sum =
      Wide(a.a) * b.a + Wide(a.b) * b.c + Wide(c.a) * d.b + Wide(c.b) * d.d;
  return (sum + ((Word{1} << 40) - 1)) >> 40;
}
Word bound(Word x) { return mass(x) * mass(sigma * x % q); }
Word inverse(Word x) {
  auto y = Word{1};
  for (auto i = q - 2; i; i >>= 1) {
    if (i & 1)
      y = y * x % q;
    x = x * x % q;
  }
  return y;
}
struct Test {
  Word s, inv, weight;
};
std::vector<Test> shifts;
struct Result {
  Word seen = 0, high = 0, worst = 0, energy = 0, ratio = 0;
};
void enumerate(Result &out, unsigned id) {
  auto begin = 1 + (q / 2) * id / workers;
  auto end = 1 + (q / 2) * (id + 1) / workers;
  auto y = sigma * begin % q;
  for (auto x = begin; x < end; ++x) {
    if (y <= q / 2) {
      auto z = mass(x) * mass(y);
      ++out.seen;
      out.worst = std::max(out.worst, z);
      if (z > limit) {
        ++out.high;
        for (auto test : shifts) {
          auto ratio = test.inv * x % q;
          Word energy = 0;
          for (auto a : shifts)
            energy += a.weight * bound(ratio * a.s % q);
          if (energy > out.energy) {
            out.energy = energy;
            out.ratio = ratio;
          }
        }
      }
    }
    y += sigma;
    if (y >= q)
      y -= q;
  }
}
}

int main() {
  static_assert(sigma * sigma % q == q - 1);
  for (auto i = 0u; i < 65536; i++) {
    Mat t{1, 0, 0, 1};
    for (auto s = 0; s < 16; s += 4) {
      int j = (i >> s) & 15;
      t = product(t,
                  {square(16 - j), square(j), square(15 - j), square(j + 1)});
    }
    table[i] = t;
  }
  for (Word i = 1; i <= Word{1} << 28; i *= 16) {
    shifts.push_back({2 * i, inverse(2 * i), 1});
    for (Word j = 1; j < i; j *= 16) {
      shifts.push_back({i + j, inverse(i + j), 2});
      shifts.push_back({i - j, inverse(i - j), 2});
    }
  }
  Word weight = 0;
  for (auto test : shifts) {
    assert(test.inv * test.s % q == 1);
    weight += test.weight;
  }
  assert(weight == 120);
  std::array<Result, workers> counts;
  std::array<std::thread, workers> threads;
  for (unsigned i = 0; i < workers; ++i)
    threads[i] = std::thread([&, i] { enumerate(counts[i], i); });
  for (auto &thread : threads)
    thread.join();
  Result total;
  for (auto &c : counts) {
    total.seen += c.seen;
    total.high += c.high;
    total.worst = std::max(total.worst, c.worst);
    if (c.energy > total.energy) {
      total.energy = c.energy;
      total.ratio = c.ratio;
    }
  }
  assert(total.seen * 4 == q - 1);
  printf(
      "orbits %llu high %llu maximum %llu energy %llu ratio %llu limit %llu\n",
      (unsigned long long)total.seen, (unsigned long long)total.high,
      (unsigned long long)total.worst, (unsigned long long)total.energy,
      (unsigned long long)total.ratio, (unsigned long long)(limit * 120));
  assert(total.energy < limit * 120);
}
