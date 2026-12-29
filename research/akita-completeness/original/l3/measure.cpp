#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <vector>

using Wide = __int128_t;
using Word = int64_t;
using namespace std;
using filesystem::path;

template <typename T> vector<T> load(const path &p, size_t n) {
  vector<T> v(n);
  ifstream f(p, ios::binary);
  f.read(reinterpret_cast<char *>(v.data()), n * sizeof(T));
  assert(f && f.peek() == EOF);
  return v;
}

constexpr array<int, 13> donors = {16, 17, 18, 19, 20, 21, 24,
                                   25, 26, 27, 28, 22, 23};

int packedMean(int i) {
  if (i % 64 < 16)
    return -1;
  return i < 64 ? -2 : 0;
}

int main(int argc, char **argv) {
  assert(argc == 2);
  path dir(argv[1]);
  auto x = load<int8_t>(dir / "L2_n0_input.i8", 3908608);
  auto m = load<int32_t>(dir / "L2_n0_mask", 30 * 63);
  auto z = load<int32_t>(dir / "L2_n0_z.i32", 131072);
  auto next = load<int8_t>(dir / "L3_n0_input.i8", 755712);
  array<Word, 256> roots{};
  for (auto &c : roots) {
    cin >> c;
    assert(cin && abs(c) <= (Word(1) << 48));
  }
  vector<int> raw(z.size());
  array<Wide, 64> powers{};
  int maxOpening = 0, maxTop = 0, maxResidual = 0;
  for (int i = 0; i < 512; i++) {
    int e = 0, h = 0;
    for (int j = 0; j < 128; j++) {
      for (int b = 0; b < 2; b++) {
        int w = ((z[128 * (i + 512 * b) + j] + 136 + 16 * 256) / 256) - 16;
        h += (j % 4 ? 2 : 1) * w * w;
      }
      if (i < 240) {
        int a = next[(3072 + i) * 128 + j];
        e += a * a;
      }
    }
    maxOpening = max(maxOpening, e);
    maxTop = max(maxTop, h);
    maxResidual = max(maxResidual, e + h);
  }
  cout << maxOpening << ' ' << maxTop << ' ' << maxResidual;
  x.resize(30 * 131072);
  for (int r = 0; r < 30; r++) {
    assert(m[63 * r] == 31);
    for (int u = 0; u < 31; u++) {
      auto k = m[63 * r + 1 + 2 * u], sign = m[63 * r + 2 + 2 * u];
      assert(0 <= k && k < 128 && abs(sign) == 1);
      for (int j = 0; j < 131072; j += 128) {
        for (int i = 0; i < 128 - k; i++)
          raw[j + i + k] += sign * x[r * 131072 + j + i];
        for (int i = 128 - k; i < 128; i++)
          raw[j + i + k - 128] -= sign * x[r * 131072 + j + i];
      }
    }
  }
  assert(raw == z);
  for (int &v : raw)
    v *= 2;
  for (int b = 0; b < 13; b++) {
    int r = donors[b];
    for (int f = 0; f < 64; f++) {
      Wide re = 0, im = 0;
      for (int j = 0; j < 31; j++) {
        int k = m[63 * r + 1 + 2 * j] * (2 * f + 1),
            sign = m[63 * r + 2 + 2 * j];
        re += sign * roots[k % 256];
        im += sign * roots[(64 - k % 256 + 256) % 256];
      }
      re = (re >= 0 ? re : -re) + 31;
      im = (im >= 0 ? im : -im) + 31;
      powers[f] += re * re + im * im;
    }
    array<int, 128> delta{};
    for (int j = 0; j < 131072; j += 128) {
      for (int i = 0; i < 128; i++)
        delta[i] = packedMean(i) - 2 * x[r * 131072 + j + i];
      for (int u = 0; u < 31; u++) {
        int k = m[63 * r + 1 + 2 * u], sign = m[63 * r + 2 + 2 * u];
        for (int i = 0; i < 128 - k; i++)
          raw[j + i + k] += sign * delta[i];
        for (int i = 128 - k; i < 128; i++)
          raw[j + i + k - 128] -= sign * delta[i];
      }
    }
    if (b < 9)
      continue;
    auto unit = Wide(1) << 96;
    auto cap = (*max_element(powers.begin(), powers.end()) + unit - 1) / unit;
    Word high = 0;
    for (int j = 0; j < 512; j++) {
      Word e = 0;
      for (int h = 0; h < 2; h++)
        for (int i = 0; i < 128; i++) {
          Word v = raw[(j + 512 * h) * 128 + i];
          e += (i % 4 ? 2 : 1) * v * v;
        }
      high = max(e, high);
    }
    cout << ' ' << Word(cap) << ' ' << (high + 3) / 4;
  }
  cout << '\n';
}
