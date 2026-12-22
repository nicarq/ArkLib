#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
using I = long long;
using V = std::array<int, 64>;
int main(int argc, char **argv) {
#ifdef NDEBUG
  return 2;
#endif
  assert(argc == 3);
  bool unit = argv[2][0] == '1';
  constexpr int R = 1024, C = 2560;
  std::array<V, R + C> u{};
  std::array<int, R + C> observed{};
  std::ifstream f(argv[1]);
  for (int i = 0; i < R + C; i++) {
    for (int &v : u[i])
      f >> v;
    int flag = 0;
    for (int j = 0; j < 64; j++)
      f >> flag;
    if (i >= R)
      f >> flag;
    auto slot = [&](int a) { observed[i] |= 1 << (a / 256 % 8); };
    if (i < R) {
      slot(256 * 109);
      slot(16768 + 11 * i);
      slot(16778 + 11 * i);
      if (!unit) {
        slot(15360 + 11 * i / 8);
        slot(15360 + (11 * i + 10) / 8);
      }
    } else {
      slot(6 * (i - R));
      if (!unit)
        slot(6 * (i - R) + 4);
    }
  }
  assert(f);
  std::array<I, 9> best{};
  std::array<int, 9> i0{}, j0{};
  for (int i = 0; i < R; i++)
    for (int j = 0; j < C; j++) {
      int mark = observed[i] | observed[R + j];
      int n = 8 - __builtin_popcount(mark);
      I price = 0;
      for (int k = 0; k < 64; k++) {
        if (mark >> (((k + 36) % 64) / 8) & 1)
          continue;
        I e = u[i][k] + u[R + j][k];
        price += 16 * std::min<I>(5011091, 265454 + (e * 6801 + 31) / 32);
      }
      if (price > best[n]) {
        best[n] = price;
        i0[n] = i;
        j0[n] = j;
      }
    }
  for (int g = 1; g <= 8; g++)
    if (best[g])
      std::cout << argv[1] << " " << 128 * g << " " << best[g] << " " << i0[g] << " " << j0[g]
                << "\n";
}
