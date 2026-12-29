#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
using namespace std;

namespace {
using Mask = array<array<int16_t, 128>, 12>;
array<array<int8_t, 128>, 12 * 512> x;
array<array<int64_t, 2977>, 2> tails;
void apply_mask(array<int16_t, 128> &out, const Mask &m, int row, int col) {
  const auto &src = x[row * 512 + col];
  for (int i = 0; i < 128; i++) {
    int s = m[row][i];
    if (!s)
      continue;
    for (int j = 0; j < 128 - i; j++)
      out[j + i] += s * src[j];
    for (int j = 128 - i; j < 128; j++)
      out[j + i - 128] -= s * src[j];
  }
}

int paired(const Mask &m) {
  int peak = 0;
  for (int h = 0; h < 3; h++) {
    for (int b = 0; b < 2; b++) {
      int z = 0;
      for (int i = 63 * b; i < 63 * (b + 1); i++)
        z += m[h][i] + m[h + 3][i];
      peak = max(peak, abs(z));
    }
  }
  for (int h = 0; h < 6; h++)
    if (m[h][126] || m[h][127])
      return 63;
  return peak;
}
}

int main() {
  ifstream in("third.i8", ios::binary), samples("sample.bin", ios::binary);
  in.read(reinterpret_cast<char *>(&x), 755712);
  assert(in.gcount() == 755712 && in.peek() == EOF);
  for (auto &v : tails)
    for (auto &p : v) {
      cin >> p;
      assert(cin && 0 <= p && p <= (1LL << 36));
    }
  Mask m;
  while (samples.read(reinterpret_cast<char *>(&m), sizeof(m))) {
    int large = 0, bad = 0;
    int64_t risk = 0, energy = 0;
    for (int j = 0; j < 512; j++) {
      array<int16_t, 128> out{};
      for (int h = 0; h < 6; h++)
        apply_mask(out, m, h, j);
      for (int v : out) {
        assert(abs(v) <= 2976);
        large += abs(v) > 240;
        risk += tails[j < 80 || j >= 240][abs(v)];
        energy += v * v;
      }
      for (int h = 6; h < 12; h++)
        apply_mask(out, m, h, j);
      for (int v : out)
        bad += v < -528 || v > 495;
    }
    cout << paired(m) << ' ' << energy << ' ' << large << ' ' << risk << ' '
         << bad << '\n';
  }
  assert(samples.eof() && !samples.gcount());
}
