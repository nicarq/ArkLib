#include "wave128.hpp"
#include <bit>
#include <cmath>

I sqrtUpper(Big x) {
  assert(x >= 0);
  I v = I(std::sqrt(double(x)));
  if (Big(v) * v < x)
    ++v;
  assert(Big(v) * v >= x && (v == 0 || Big(v - 1) * (v - 1) < x));
  return v;
}

I charge(I t, I l, Big fourW) {
  I answer = INT64_MAX;
  I v = up(fourW, 4 * l);
  for (auto [s, b] : std::array<std::pair<int, int>, 17>{{{5000, 1932},
                                                          {6000, 3163},
                                                          {6500, 3999},
                                                          {7000, 5040},
                                                          {7400, 6071},
                                                          {7800, 7342},
                                                          {8000, 8095},
                                                          {8200, 8948},
                                                          {8400, 9926},
                                                          {8600, 11062},
                                                          {8800, 12403},
                                                          {9000, 14026},
                                                          {9200, 16058},
                                                          {9400, 18735},
                                                          {9600, 22589},
                                                          {9800, 29321},
                                                          {9900, 36152}}}) {
    Big ws = Big(t) * s + Big(2240000) * l + Big(b) * v;
    answer = std::min(answer, I(266 * ws / (1000 * s)));
  }
  return answer;
}

using Vector = std::array<I, 16>;
struct Gram {
  std::array<Vector, 16> x{}, y{};

  void set(int i, int j, I a, I b) {
    x[i][j] = x[j][i] = a;
    y[i][j] = b;
    y[j][i] = -b;
  }
  I rowBound() const {
    I s = 0;
    for (int i = 0; i < 16; ++i) {
      I t = 0;
      for (int j = 0; j < 16; ++j)
        t += std::abs(x[i][j]) + std::abs(y[i][j]);
      s = std::max(s, t);
    }
    return s;
  }
  I bound(int depth) const {
    I s = rowBound();
    if (!depth || s == 0)
      return s;
    int shift = std::max(0, 2 * int(std::bit_width(uint64_t(s))) - 26);
    I scale = I{1} << shift;
    Gram square;
    for (int i = 0; i < 16; ++i)
      for (int j = 0; j <= i; ++j) {
        I a = 0, b = 0;
        for (int k = 0; k < 16; ++k) {
          a += x[i][k] * x[j][k] + y[i][k] * y[j][k];
          b += y[i][k] * x[j][k] - x[i][k] * y[j][k];
        }
        square.set(i, j, a / scale, b / scale);
      }
    I b = square.bound(depth - 1) + 32;
    if (Big(b) * scale >= Big(s) * s)
      return s;
    return sqrtUpper(Big(b) * scale);
  }
};

using PairGrid = std::array<std::array<Big, 8>, 8>;
using Heights = std::array<I, 128>;
using Projected = std::array<std::array<I, 128>, 480>;
using Tiles = std::array<I, 8>;

struct Tile {
  Tiles trace{};
  PairGrid squares{};
  Heights largest{};
  std::array<Heights, 8> one{};
  Projected proj{};

  void add(const std::vector<Cell> &data, const RootTable &table, int z) {
    for (int i = 0; i < 16; ++i) {
      const int p = 171 * (512 + 8 * z + i / 2 - 2) % 512 + 512 * (i % 2);
      for (int r = 0; r < 30; ++r) {
        const Cell &x = data[1024 * r + p];
        for (int b : x) {
          assert(-16 <= b && b <= 16);
          trace[i / 2] += 224 * b * b;
        }
        for (int k = 0; k < 128; ++k) {
          int a = 0;
          for (int j = 0; j < 128; ++j)
            a += table[k][j] * x[j];
          proj[30 * i + r][k] = a;
        }
      }
    }
    for (int k = 0; k < 64; ++k)
      read(k);
  }

  void read(int k) {
    Gram gram;
    Vector len{};
    for (int i = 0; i < 16; ++i) {
      for (int j = 0; j <= i; ++j) {
        I x = 0, y = 0;
        for (int r = 0; r < 30; ++r) {
          auto &p = proj[30 * i + r];
          auto &q = proj[30 * j + r];
          x += p[k] * q[k] + p[k + 64] * q[k + 64];
          y += p[k + 64] * q[k] - p[k] * q[k + 64];
        }
        gram.set(i, j, x / (D * D), y / (D * D));
      }
      len[i] = sqrtUpper(gram.x[i][i] + 1);
    }
    I lambda = gram.bound(3) + 32;
    largest[k] = largest[127 - k] = 2 * (lambda + 2 * sqrtUpper(lambda) + 1);
    for (int i = 0; i < 16; ++i) {
      for (int j = 0; j < 16; ++j) {
        I x = gram.x[i][j], y = gram.y[i][j];
        I entry = sqrtUpper(x * x + y * y) + 3 + (len[i] + len[j] + 3) / 4;
        squares[i / 2][j / 2] += Big(2) * entry * entry;
      }
      if (i % 2 == 1) {
        int j = i - 1;
        I a = gram.x[i][i], b = gram.x[j][j], x = gram.x[i][j],
          y = gram.y[i][j];
        I v = a + b + sqrtUpper((a - b) * (a - b) + 4 * (x * x + y * y)) + 6;
        one[i / 2][k] = one[i / 2][127 - k] = v + sqrtUpper(v) + 1;
      }
    }
  }

  static I norm(const Heights &h) {
    I s = 1;
    for (int k = 0; k < 16; ++k)
      s = std::max(s, weighted({h[k], h[k + 32], h[k + 64], h[k + 96]}));
    return s;
  }
  void write() const {
    I top = norm(largest);
    Tiles limit{};
    for (int i = 0; i < 8; ++i)
      limit[i] = norm(one[i]);
    std::array<I, 256> qs{}, hs{};
    for (unsigned mask = 1; mask < 256; ++mask) {
      int n = std::popcount(mask);
      I t = 0, l = 0;
      Big w = 0;
      for (int j = 0; j < 8; ++j)
        if (mask >> j & 1) {
          t += trace[j];
          l += limit[j];
          for (int h = 0; h < 8; ++h)
            if (mask >> h & 1)
              w += squares[j][h];
        }
      l = std::min(l, top);
      I q = charge(t, l, std::min(Big(13) * w, Big(4) * t * l));
      I h = 28672 * n;
      for (int j = 1; j <= 7; ++j) {
        I a = 256 * j - 136, b = a + 256;
        h = std::min(h, 448 * n * j * j + (2 * j + 1) * (q - 448 * n * a * a) /
                                              (b * b - a * a));
      }
      if (!t)
        q = h = 0;
      for (unsigned v = (mask - 1) & mask; v; v = (v - 1) & mask) {
        q = std::min(q, qs[v] + qs[v ^ mask]);
        h = std::min(h, hs[v] + hs[v ^ mask]);
      }
      qs[mask] = q;
      hs[mask] = h;
    }
    for (I x : qs)
      std::cout << x << " ";
    for (I x : hs)
      std::cout << x << " ";
  }
};
int main(int argc, char **argv) {
  auto table = readRoots();
  for (int a = 1; a < argc; ++a) {
    auto data = readData(argv[a]);
    for (int z = 0; z < 64; ++z) {
      Tile x;
      x.add(data, table, z);
      x.write();
    }
    std::cout << std::endl;
  }
}
