#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <string>

using Count = __uint128_t;
using Int = std::int64_t;
using Key = std::array<Int, 5>;

constexpr Int q = (Int(1) << 32) - 99;

struct Pair {
  Int offset;
  int even;
  int odd;
};

struct State {
  Int sum;
  std::array<Pair, 4> pairs;
};

struct Interval {
  Int lo, hi;
};

std::array<std::array<Interval, 3>, 11> intervals;
int next_interval[10][3][8];
std::array<std::map<Key, Count>, 11> counts;

void initialize() {
  for (int j = 0; j <= 10; j++) {
    Int shrink = j == 0 ? 50 : j == 1 ? 7 : 1;
    Int radius = (Int(1) << (31 - 3 * j)) - shrink;
    intervals[j][0] = {-radius - (j != 2), radius - (j == 2)};
    intervals[j][1] = {-radius, radius};
    intervals[j][2] = {-radius + (j == 2), radius + (j != 2)};
  }
  assert(2 * intervals[0][1].hi + 1 == q);
  for (int j = 0; j < 10; j++)
    for (int t = 0; t < 3; t++) {
      if (j == 0 && t != 1)
        continue;
      for (int d = -4; d <= 3; d++) {
        Interval old = intervals[j][t];
        assert(old.lo <= d && d <= old.hi);
        int found = -1;
        for (int k = 0; k < 3; k++) {
          Interval target = intervals[j + 1][k];
          if (target.lo == (old.lo - d) / 8 && target.hi == (old.hi - d) / 8)
            found = k;
        }
        assert(found >= 0);
        next_interval[j][t][d + 4] = found;
      }
    }
}

Key canonical(const State &s) {
  Int lowest = s.pairs[0].offset;
  for (Pair p : s.pairs)
    lowest = std::min(lowest, p.offset);
  Key key{std::abs(s.sum)};
  for (int i = 0; i < 4; i++) {
    Pair p = s.pairs[i];
    if (s.sum < 0)
      std::swap(p.even, p.odd);
    key[i + 1] = 9 * (p.offset - lowest) + 3 * p.even + p.odd;
  }
  std::sort(key.begin() + 1, key.end());
  return key;
}

Count completion(const State &s) {
  Count total = 0;
  const Int base = -s.pairs[0].offset;
  for (Int t = base - 4; t <= base + 4; t++) {
    Int target = s.sum + 4 * t;
    for (Pair p : s.pairs)
      target += p.offset;
    if (target % 2)
      continue;
    target /= 2;
    Int lo[4], hi[4];
    for (int i = 0; i < 4; i++) {
      Pair p = s.pairs[i];
      Interval x = intervals[10][p.even], y = intervals[10][p.odd];
      lo[i] = std::max(x.lo, t + p.offset - y.hi);
      hi[i] = std::min(x.hi, t + p.offset - y.lo);
    }
    for (Int a = lo[0]; a <= hi[0]; a++)
      for (Int b = lo[1]; b <= hi[1]; b++) {
        Int remaining = target - a - b;
        Int l = std::max(lo[2], remaining - hi[3]),
            h = std::min(hi[2], remaining - lo[3]);
        total += std::max(Int(0), h - l + 1);
      }
  }
  return total;
}

std::string decimal(Count n) {
  if (n < 10)
    return std::to_string(int(n));
  return decimal(n / 10) + char('0' + n % 10);
}

Int digit(Int n) { return (n % 8 + 12) % 8 - 4; }

Count descend(const State &s, int j) {
  Key key = canonical(s);
  auto &table = counts[j];
  auto seen = table.find(key);
  if (seen != table.end())
    return seen->second;
  if (j == 10)
    return table[key] = completion(s);
  Int twice = s.sum;
  for (Pair p : s.pairs)
    twice += p.offset;
  assert(twice % 2 == 0);
  std::array<Count, 57> mass{};
  Count total = 0;
  for (int g = 0; g < 8; g++)
    for (Int a = -4; a <= 3; a++)
      for (Int b = -4; b <= 3; b++)
        for (Int c = -4; c <= 3; c++) {
          Int x[4] = {a, b, c, digit(twice / 2 + 2 * g - a - b - c)};
          Int signed_digits = 0;
          State child{};
          for (int i = 0; i < 4; i++) {
            Pair p = s.pairs[i];
            Int y = digit(p.offset + g - x[i]);
            signed_digits += x[i] - y;
            child.pairs[i] = {(p.offset + g - x[i] - y) / 8,
                              next_interval[j][p.even][x[i] + 4],
                              next_interval[j][p.odd][y + 4]};
          }
          assert((s.sum - signed_digits) % 8 == 0);
          child.sum = (s.sum - signed_digits) / 8;
          Count weight = descend(child, j + 1);
          assert(total + weight >= total);
          total += weight;
          mass[28 + signed_digits] += weight;
        }
  table[key] = total;
  if (total) {
    std::cout << j << ' ' << decimal(total);
    for (int i = 0; i <= 56; i++)
      if ((s.sum + 28 - i) % 8 == 0)
        std::cout << ' ' << decimal(mass[i]);
    std::cout << '\n';
  }
  return total;
}

int main() {
  initialize();
  Count all = 0;
  int choices[] = {1, 4, 6, 4};
  for (int k = 0; k < 4; k++)
    for (int w = k % 2; w < 4 - std::min(k, 4 - k); w += 2) {
      State s{};
      s.sum = w * q;
      for (int i = 0; i < 4; i++)
        s.pairs[i] = {i < k ? q : 0, 1, 1};
      Count count = descend(s, 0);
      int copies = choices[k] * (1 + (w > 0));
      for (int i = 0; i < copies; i++) {
        assert(all + count >= all);
        all += count;
      }
    }
  assert(all == Count(q) * q * q * q);
}
