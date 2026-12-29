#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>

using U = uint64_t;
constexpr U p = (1ULL << 32) - 99;
constexpr U grid = 1ULL << 20;
static U hist[6000];

U square(U y) {
  auto r = static_cast<int>((y + 32) % 64) - 32;
  return r * r;
}

U upper_digit(U x, U b) {
  U z = x % p;
  U w = (std::min(z, p - z) << 26) / p + b;
  return w * w;
}

int main() {
  for (U y = 0; y <= p / 2; y++) {
    U a = y * 20 <= 9 * p ? 0 : ((y * 20 - 9 * p) * grid) / (2 * p);
    U sum =
        ((grid - a) * square(y) + a * (1024 + square(y + 64 - p % 64))) * grid;
    sum += upper_digit(y << 20, 1335296) + upper_digit(y << 14, 545152);
    sum += upper_digit(y << 8, 532806) + upper_digit(y << 2, 532613);
    U bin = sum / (grid * grid);
    assert(bin < 6000);
    hist[bin] += 1 + (y != 0);
  }
  for (U i = 0; i < 6000; i++)
    if (hist[i])
      std::printf("%u %llu\n", static_cast<unsigned>(i),
                  static_cast<unsigned long long>(hist[i]));
}
