#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
using std::uint64_t;
using u128 = __uint128_t;
constexpr uint64_t q = (1ULL << 32) - 99, sigma = 983270775, scale = 1ULL << 36,
                   cut = 1ULL << 21;
constexpr uint64_t envelope(uint64_t r) {
  return std::min(20 * scale, (3168 * scale + r - 1) / r);
}
u128 small(uint64_t c) {
  uint64_t x = 0;
  u128 s = 0;
  for (uint64_t r = 1; r <= cut; ++r) {
    x = (x + c) % q;
    uint64_t y = std::min(x, q - x);
    s += u128(envelope(r)) * envelope(y);
  }
  return s;
}
int main() {
  static_assert(sigma * sigma % q == q - 1);
  uint64_t c = sigma, ci = q - sigma;
  for (int d = 0; d < 8; ++d) {
    assert(c * ci % q == 1);
    const u128 den = u128(scale) * scale;
    const u128 num =
        2 * (small(c) + small(ci)) + 660 * u128(envelope(cut)) * scale;
    const auto m = uint64_t((num * 1000 + den - 1) / den);
    std::cout << d << " " << m << " thousandths\n";
    assert(m <= 4100);
    c = c * 16 % q;
    while (ci % 16 != 0)
      ci += q;
    ci /= 16;
  }
}
