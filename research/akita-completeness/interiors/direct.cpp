#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>

using Moment = unsigned __int128;
using Table = std::array<Moment, 7>;

void print(Moment z) {
  if (z >= 10)
    print(z / 10);
  std::cout << int(z % 10);
}

template <unsigned D> Table evaluate() {
  constexpr unsigned length = 1 << (D - 1);
  std::array<unsigned, D - 1> shifts = {};
  uint64_t seen = 0;
  Table total = {};
  int choose[17][17] = {};
  for (int i = 0; i <= 16; ++i) {
    choose[i][0] = 1;
    for (int j = 1; j <= i; ++j)
      choose[i][j] = choose[i - 1][j - 1] + choose[i - 1][j];
  }
  auto run = [&]() {
    unsigned weight = 1;
    int last = -1;
    unsigned mult = 1;
    for (unsigned j = 0; j < D - 1; j++) {
      mult = (int(shifts[j]) == last) ? mult + 1 : 1;
      weight = weight * (j + 1) / mult;
      if (shifts[j] && shifts[j] < 128)
        weight *= 2;
      last = shifts[j];
    }
    seen += weight;
    unsigned points[length] = {};
    int unit[256 + 5] = {}, sign[256 + 5] = {}, digits[16] = {};
    for (unsigned i = 1; i < length; ++i) {
      int j = __builtin_ctz(i);
      points[i] = (points[i - (1 << j)] + shifts[j]) & 255;
    }
    int base = 0, digit = 0;
    for (unsigned i = 0; i < length; ++i) {
      int eta = (__builtin_parity(i) ? -1 : 1);
      base += eta * int(points[i]);
      digit += eta * int(points[i] % 16);
      unit[255 - points[i]]++;
      sign[255 - points[i]] += eta;
      digits[15 - points[i] % 16] += eta;
    }
    for (int j = 0; j < 5; j++) {
      unit[256 + j] = unit[j];
      sign[256 + j] = sign[j];
    }
    assert(base % 256 == 0 && digit % 16 == 0);
    int cell[17][17] = {};
    int histogram[6][17] = {};
    for (int x = 0; x < 256; x++) {
      ++cell[base / 256 + 8][digit / 16 + 8];
      int extent = 0, signed_sum = 0;
      for (int cap = 0; cap <= 5; cap++) {
        if (cap) {
          extent += unit[x + cap - 1];
          signed_sum += sign[x + cap - 1];
        }
        int r = base / 256 + 8 + (extent - signed_sum) / 2;
        for (int j = 0; j <= extent; ++j)
          histogram[cap][r - j] += choose[extent][j];
      }
      base -= 256 * sign[x];
      digit -= 16 * digits[x % 16];
    }
    for (unsigned cap = 0; cap < 6; ++cap) {
      for (int z : histogram[cap])
        total[cap] += Moment(weight) * z * z;
    }
    for (auto &row : cell) {
      for (int z : row)
        total[6] += Moment(weight) * z * z;
    }
  };
  auto visit = [&](auto &self, unsigned index, unsigned low) -> void {
    if (index == D - 1) {
      run();
      return;
    }
    for (unsigned step = low; step <= 128; ++step) {
      shifts[index] = step;
      self(self, index + 1, step);
    }
  };
  visit(visit, 0, 0);
  assert(seen == (uint64_t(1) << (8 * (D - 1))));
  return total;
}

int main() {
  for (int d : {4, 5}) {
    auto values = d == 4 ? evaluate<4>() : evaluate<5>();
    for (int k = 0; k < 7; ++k) {
      std::cout << d << " " << k << " ";
      print(values[k]);
      std::cout << "\n";
    }
  }
}
