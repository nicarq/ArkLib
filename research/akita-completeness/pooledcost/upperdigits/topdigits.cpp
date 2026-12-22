#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>

using Count = std::uint64_t;

struct Vertex {
  int first;
  int second;
  int wrap;
  Vertex operator-(Vertex other) const {
    return {first - other.first, second - other.second, wrap - other.wrap};
  }
};

constexpr int radius = 56;

void measure(int width, int step, int carry) {
  const int length = 4 * width;
  assert((width == 8 && step == 8) || (width == 64 && step == 32));
  Count mass[17][2 * radius + 1][2 * radius + 1] = {};
  Vertex digit[384], first[384], second[384], third[384];
  for (int t = 0; t < length + 4 * step; ++t) {
    int x = t + carry + 4;
    digit[t] = {x % 8 - 4, width == 8 ? 0 : (x / 8 + 4) % 8 - 4,
                int(t >= length)};
  }
  auto multiplicity = [&](int i) { return i == 0 ? step : 2 * (step - i); };
  Count total = 0, interior = 0, matching = 0;
  for (int a = 0; a < step; ++a) {
    for (int t = 0; t < length + 3 * step; ++t)
      first[t] = digit[t + a] - digit[t];
    for (int b = 0; b <= a; ++b) {
      for (int t = 0; t < length + 2 * step; ++t)
        second[t] = first[t + b] - first[t];
      for (int c = 0; c <= b; ++c) {
        for (int t = 0; t < length + step; ++t)
          third[t] = second[t + c] - second[t];
        for (int d = 0; d <= c; ++d) {
          int permutations = 24, run = 1, previous = -1;
          for (int x : {a, b, c, d}) {
            if (x == previous)
              permutations /= ++run;
            else
              run = 1;
            previous = x;
          }
          Count ways = Count(permutations) * multiplicity(a) * multiplicity(b) *
                       multiplicity(c) * multiplicity(d);
          int end = length - a - b - c - d;
          assert(0 < end);
          total += ways * length;
          interior += ways * end;
          for (int t = 0; t < length; ++t) {
            auto v = third[t + d] - third[t];
            if (t < end && !v.first && !v.second)
              matching += ways;
            assert(-8 <= v.wrap && v.wrap <= 8);
            assert(-radius <= v.first && v.first <= radius);
            assert(-radius <= v.second && v.second <= radius);
            mass[8 + v.wrap][radius + v.first][radius + v.second] += ways;
          }
        }
      }
    }
  }
  Count found = 0, maximum = 0;
  for (auto &plane : mass) {
    Count best = 0;
    for (auto &row : plane)
      for (Count v : row) {
        best = std::max(best, v);
        found += v;
      }
    maximum += best;
  }
  assert(found == total);
  Count grid = length;
  for (int i = 0; i < 8; ++i)
    grid *= step;
  assert(grid == total);
  std::cout << width << ' ' << step << ' ' << carry << ' ' << total << ' '
            << interior << ' ' << matching << ' ' << maximum << '\n';
}
int main() {
  for (int c : {0, 1}) {
    measure(8, 8, c);
    measure(64, 32, c);
  }
}
