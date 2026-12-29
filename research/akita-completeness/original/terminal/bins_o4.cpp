#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
using I = int64_t;
using U = uint64_t;
constexpr I p = (1LL << 32) - 99;
constexpr I s = 16;
static U hist[7][1200 * s];

template <unsigned j> I square(I y) {
  constexpr I n = 1LL << (6 * j);
  auto residue = static_cast<U>(y + 32 * ((n - 1) / 63));
  auto k = static_cast<I>((residue / n + 32) % 64) - 32;
  return k * k;
}

template <unsigned j, I a, I b> I fade(I y) {
  auto v = square<j>(y);
  auto x = b * 2 * std::abs(y) - (b - 2 * a) * p;
  if (x <= 0)
    return v * s;
  auto alt = square<j>(y < 0 ? y + p : y - p);
  return v * s + s * x * ((j ? 63 : 1024) + alt - v) / (4 * a * p);
}

I g(I y) {
  auto d = static_cast<I>(static_cast<U>(y + 32) % 64) - 32;
  return 128 * std::max<I>(0, std::abs(d) - 24);
}
I peak(I y) {
  auto x = 10 * y - 2 * p;
  return s * g(y) + (x > 0 ? s * x * g(y - p) / (3 * p) : 0);
}
I upper(I y) {
  auto t = (U(y) << 26) / p + 545259;
  return static_cast<I>(t * t >> 36);
}
int main() {
  for (I t = 0; t <= p / 2; t++) {
    auto w = 1 + (t != 0);
    hist[0][fade<0, 1, 250>(t)] += w;
    hist[1][fade<0, 1, 25>(t)] += w;
    hist[2][peak(t)] += w;
    hist[6][fade<0, 1, 100>(t)] += w;
    hist[3][upper(t)] += w;
    for (I i = 0; i < w; i++) {
      auto y = i ? -t : t;
      hist[4][fade<2, 2, 25>(y)]++;
      hist[5][fade<4, 2, 25>(y)]++;
    }
  }
  for (int i = 0; i < 7; i++) {
    U n = 0;
    for (int j = 0; j < 1200 * s; j++)
      if (hist[i][j]) {
        n += hist[i][j];
        std::printf("%d %d %llu\n", i, j, (unsigned long long)hist[i][j]);
      }
    assert(n == p);
  }
}
