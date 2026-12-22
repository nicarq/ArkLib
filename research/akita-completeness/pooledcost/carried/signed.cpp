#include <algorithm>
#include <array>
#include <cassert>
#include <iomanip>
#include <iostream>
#include <numeric>
using I = __int128_t;
using Dist = std::array<I, 16>;
struct State {
  Dist v{}, D[4]{};
  int n[4]{};
  State() { v[0] = 1; }
  void extend(int a) {
    State old = *this;
    n[a - 1]++;
    for (int k = 0; k < 16; k++) {
      int x = (k + 16 - a) % 16, y = (k + a) % 16;
      v[k] = old.v[x] + old.v[y];
      for (int j = 0; j < 4; j++)
        D[j][k] = old.D[j][x] + old.D[j][y] + (a == j + 1 ? old.v[x] - old.v[y] : 0);
    }
  }
};
int hits[3]{};
void check(const State &t) {
  I den = I(1) << std::accumulate(t.n, t.n + 4, 0);
  assert(std::accumulate(t.v.begin(), t.v.end(), I(0)) == den);
  for (int offset : {0, 8}) {
    I square = 0, ss[4]{};
    for (int k = 0; k < 16; k++) {
      int v = ((k + offset + 8) % 16) - 8;
      square += v * v * t.v[k];
      for (int i = 0; i < 4; i++)
        ss[i] += t.D[i][k] * (v == -8 ? 0 : v);
    }
    I full = square, small = square;
    for (int i = 0; i < 4; i++) {
      full += 2 * std::max((15 - i) * ss[i], -(i + 9) * ss[i]);
      small -= 2 * (i + 1) * ss[i];
    }
    assert(full * 8 <= 2427 * den);
    hits[0] += (full * 8 == 2427 * den);
    if (!offset) {
      assert(small <= 53 * den && square <= 32 * den);
      assert(small + 256 * square <= 8224 * den);
      hits[1] += (small == 53 * den);
      hits[2] += (small + 256 * square == 8224 * den);
    }
  }
}
int main() {
#ifdef NDEBUG
  return 3;
#endif
  State a;
  int count = 0;
  for (int i = 0; i < 90; i++, a.extend(1)) {
    auto b = a;
    for (int j = 0; i + j < 90; j++, b.extend(2)) {
      auto c = b;
      for (int k = 0; i + j + k < 90; k++, c.extend(3)) {
        auto d = c;
        for (int h = 0; h < 4; h++, d.extend(4)) {
          check(d);
          count++;
        }
      }
    }
  }
  std::cout << "checked " << count << " profiles, equality counts " << hits[0] << " " << hits[1]
            << " " << hits[2] << "\n";
  assert(count == 4 * 90 * 91 * 92 / 6 && hits[0] && hits[1] && hits[2]);
}
