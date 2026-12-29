#include "wave128.hpp"

int main(int argc, char **argv) {
  auto table = readRoots();
  for (int a = 1; a < argc; ++a) {
    auto data = readData(argv[a]);
    for (int p = 0; p < 512; ++p) {
      I T = 0;
      std::array<std::array<I, 128>, 60> proj{};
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
          proj[r][k] = u;
        }
      }
      std::array<I, 128> largest{};
      Big V = 0, W = 0;
      for (int k = 0; k < 64; ++k) {
        I A = 0, B = 0, X = 0, Y = 0;
        for (int r = 0; r < 60; r += 2) {
          I a = proj[r][k], b = proj[r][k + 64], c = proj[r + 1][k],
            d = proj[r + 1][k + 64];
          A += a * a + b * b;
          B += c * c + d * d;
          X += a * c + b * d;
          Y += a * d - b * c;
        }
        A /= D * D;
        B /= D * D;
        X /= D * D;
        Y /= D * D;
        I delta = rootup((A - B) * (A - B) + 4 * (X * X + Y * Y));
        for (int sign : {1, -1}) {
          I e = A + B + sign * delta + 6;
          assert(e >= 0);
          I h = e + rootup(e) + 1;
          if (sign == 1)
            largest[k] = largest[127 - k] = h;
          V += Big(2) * h * h;
          W += Big(2) * h * h * h;
        }
      }
      I L = 1;
      for (int k = 0; k < 32; ++k)
        L = std::max(L, weighted({largest[k], largest[k + 32], largest[k + 64],
                                  largest[k + 96]}));
      Big sum = 85000 * Big(T) + 21100000 * Big(L) +
                36125 * Big(up(13 * V, 16 * L)) + 68600 * Big(up(W, L * L));
      I Q = I(266 * sum / 85000000);
      I H = 28672;
      for (int j = 1; j < 8; ++j) {
        I lo = 256 * j - 136, hi = lo + 256;
        H = std::min(H, 448 * j * j + (2 * j + 1) * (Q - 448 * lo * lo) /
                                          (hi * hi - lo * lo));
      }
      if (!T)
        H = 0;
      std::cout << (T ? Q : 0) << " " << H << " ";
    }
    std::cout << std::endl;
  }
}
