#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>

#ifdef NDEBUG
#error assertions_required
#endif

using Cell = std::array<int8_t, 128>;
using I = int64_t;
constexpr I D = 1 << 14;

int main(int argc, char **argv) {
  std::array<I, 256> root{};
  for (auto &r : root) {
    int64_t x;
    std::cin >> x;
    assert(std::cin && -D <= x && x <= D);
    r = x;
  }
  std::array<std::array<int32_t, 128>, 128> table{};
  for (int k = 0; k < 64; ++k)
    for (int j = 0; j < 128; ++j) {
      int i = (2 * k + 1) * j % 256;
      table[k][j] = root[i];
      table[k + 64][j] = root[(320 - i) % 256];
    }
  for (int a = 1; a < argc; ++a) {
    std::vector<Cell> data(30720);
    std::ifstream in(argv[a], std::ios::binary);
    in.read(reinterpret_cast<char *>(data.data()), 30536 * 128);
    assert(in && in.peek() == std::char_traits<char>::eof());
    for (int p = 0; p < 512; ++p) {
      I T = 0;
      std::array<I, 64> A{};
      for (int r = 0; r < 60; ++r) {
        const Cell &x = data[512 * r + p];
        for (int b : x) {
          assert(-16 <= b && b <= 16);
          T += 224 * b * b;
        }
        for (int k = 0; k < 128; ++k) {
          int u = 0;
          for (int j = 0; j < 128; ++j)
            u += table[k][j] * x[j];
          I d = std::abs(u) + 2048;
          A[k % 64] += d * d;
        }
      }
      I L = 0;
      for (I b : A)
        L = std::max(L, (2 * b + D * D - 1) / (D * D));
      I Q = 27 * 2 * 694 * (T + 160 * L) / (75 * 1000);
      I H = 28672;
      for (int j = 1; j < 8; ++j) {
        I lo = 256 * j - 136, hi = lo + 256;
        H = std::min(H, 448 * j * j + (2 * j + 1) * (Q - 448 * lo * lo) /
                                          (hi * hi - lo * lo));
      }
      if (!T)
        H = 0;
      std::cout << H << " ";
    }
    std::cout << std::endl;
  }
}
