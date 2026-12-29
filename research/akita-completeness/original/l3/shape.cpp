#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <vector>

using namespace std;
using Word = int64_t;
using Wide = __int128_t;
constexpr Word unit = 1 << 18;
constexpr array<int, 11> rows{16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28};
using Cell = array<int32_t, 128>;
struct Wave {
  Cell re, im;
};
struct Gram {
  Wide d0 = 0, d1 = 0, r = 0, s = 0, error = 0;
};
Word ceiling(Wide x) {
  assert(x >= 0);
  return Word((x + unit * unit - 1) / (unit * unit));
}
Word root(Word x) {
  Word y = Word(sqrt(double(x)));
  while (y * y < x)
    ++y;
  while (y > 0 && (y - 1) * (y - 1) >= x)
    --y;
  return y;
}
bool valid(Word hi, Word second, Word half) {
  if (hi <= half)
    return true;
  Word gap = half - second;
  return gap > 0 && (hi - half) * (4 * gap + 3 * half) <= half * gap;
}
Word spectral(Word hi, Word second) {
  Word a = 0, b = hi;
  while (a < b) {
    Word m = (a + b) / 2;
    if (valid(hi, second, m))
      b = m;
    else
      a = m + 1;
  }
  assert(valid(hi, second, b));
  return 2 * b;
}
Word dot(const Cell &x, const Cell &y) {
  int32_t v = 0;
  for (int i = 0; i < 128; i++)
    v += x[i] * y[i];
  return v;
}
void check(const char *name, const array<Wave, 64> &waves) {
  ifstream file(name, ios::binary);
  vector<int8_t> x(30 * 131072);
  file.read(reinterpret_cast<char *>(x.data()), 3908608);
  assert(file && file.peek() == EOF);
  Word maxTrace = 0, maxOp = 0, maxFrob = 0;
  for (int j = 0; j < 512; j++) {
    array<Gram, 64> G{};
    Word tr = 0;
    for (int b = 0; b < 30; b++) {
      bool donor = find(rows.begin(), rows.end(), b) != rows.end();
      Cell u{}, v{};
      Word a = 0, d = 0;
      for (int i = 0; i < 128; i++) {
        int off = (b * 1024 + j) * 128 + i;
        int m = i % 64 < 16 ? -1 : (i < 64 ? -2 : 0);
        u[i] = donor ? m : 2 * x[off];
        v[i] = donor ? m : 2 * x[off + 512 * 128];
        assert(abs(u[i]) <= 32 && abs(v[i]) <= 32);
        tr += 56 * (u[i] * u[i] + v[i] * v[i]);
        a += abs(u[i]);
        d += abs(v[i]);
      }
      for (int f = 0; f < 64; f++) {
        auto &g = G[f];
        const auto &w = waves[f];
        Word r = dot(u, w.re), s = dot(u, w.im), t = dot(v, w.re),
             l = dot(v, w.im);
        g.d0 += (abs(r) + a) * (abs(r) + a) + (abs(s) + a) * (abs(s) + a);
        g.d1 += (abs(t) + d) * (abs(t) + d) + (abs(l) + d) * (abs(l) + d);
        g.r += r * t + s * l;
        g.s += s * t - r * l;
        g.error += a * (abs(t) + abs(l)) + d * (abs(r) + abs(s)) + 2 * a * d;
      }
    }
    array<Word, 128> upper{};
    Word m2 = 0;
    for (int f = 0; f < 64; f++) {
      const auto &g = G[f];
      Word a = ceiling(g.d0), d = ceiling(g.d1),
           r = ceiling((g.r < 0 ? -g.r : g.r) + g.error),
           s = ceiling((g.s < 0 ? -g.s : g.s) + g.error);
      assert(max({a, d, r, s}) < 100000000);
      upper[f] = upper[127 - f] =
          (a + d + root((a - d) * (a - d) + 4 * (r * r + s * s)) + 1) / 2;
      m2 += a * a + d * d + 2 * (r * r + s * s);
    }
    maxTrace = max(tr, maxTrace);
    maxFrob = max((13 * m2 + 1) / 2, maxFrob);
    for (int f = 0; f < 32; f++) {
      array<Word, 4> y = {upper[f], upper[f + 32], upper[f + 64],
                          upper[f + 96]};
      sort(y.begin(), y.end());
      maxOp = max(maxOp, spectral(y[3], y[2]));
    }
  }
  cout << maxTrace << ' ' << maxFrob << ' ' << maxOp << '\n';
}

int main(int argc, char **argv) {
  assert(argc > 1);
  array<int32_t, 256> c{};
  for (auto &x : c) {
    Word y;
    cin >> y;
    assert(cin && abs(y) <= (Word(1) << 48));
    Word z = (abs(y) + (Word(1) << 30)) >> 31;
    x = int32_t(y < 0 ? -z : z);
    assert(abs(x) <= (1 << 17));
  }
  array<Wave, 64> waves;
  for (int f = 0; f < 64; f++) {
    for (int i = 0; i < 128; i++) {
      int k = (i * (2 * f + 1)) % 256;
      waves[f].re[i] = c[k];
      waves[f].im[i] = c[(320 - k) % 256];
    }
  }
  for (int i = 1; i < argc; i++)
    check(argv[i], waves);
}
