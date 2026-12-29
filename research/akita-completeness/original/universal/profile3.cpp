#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
template <class T> vector<T> readData(filesystem::path p, int n) {
  vector<T> a(n);
  ifstream f(p, ios::binary);
  f.read(reinterpret_cast<char *>(a.data()), n * sizeof(T));
  assert(f && f.peek() == EOF);
  return a;
}
int main(int argc, char **argv) {
  const bool mixed = argc == 3 && string(argv[2]) == "--mixed";
  assert(argc == 2 || mixed);
  filesystem::path p(argv[1]);
  auto x = readData<int8_t>(p / "L2_n0_input.i8", 3908608);
  auto m = readData<int32_t>(p / "L2_n0_mask", 30 * 63);
  auto y = readData<int8_t>(p / "L3_n0_input.i8", 755712);
  auto z = readData<int32_t>(p / "L2_n0_z.i32", 131072);
  x.resize(30 * 131072);
  vector<int> raw(z.size()), twice(z.size());
  for (int r = 0; r < 30; r++) {
    assert(m[63 * r] == 31);
    for (int t = 0; t < 31; t++) {
      auto c = m[63 * r + 1 + 2 * t], s = m[63 * r + 2 + 2 * t];
      assert(c >= 0 && c < 128 && abs(s) == 1);
      for (int j = 0; j < 131072; j += 128)
        for (int wrap = 0; wrap < 2; wrap++)
          for (int i = wrap ? 128 - c : 0; i < (wrap ? 128 : 128 - c); i++) {
            int k = j + i + c - 128 * wrap, l = wrap ? -s : s;
            int a = x[131072 * r + j + i];
            raw[k] += l * a;
            const auto cell = j / 128;
            const bool donor =
                (r >= 24 && r <= 28) || (mixed && ((r == 29 && cell < 192) ||
                                                   (r == 23 && cell >= 704)));
            twice[k] += l * (donor ? (i % 64 < 16 ? -1
                                      : i < 64    ? -2
                                                  : 0)
                                   : 2 * a);
          }
    }
  }
  if (raw != z) {
    for (int i = 0; i < 20; i++)
      cerr << raw[i] << " " << z[i] << "\n";
    return 2;
  }
  auto digit = [](int x, int plane) {
    for (int d = 0; d < plane; d++)
      x = (x + 8 + 65536) / 16 - 4096;
    return (x + 8 + 65536) % 16 - 8;
  };
  for (int k = 0; k < 1024; k++)
    for (int d = 0; d < 3; d++)
      for (int i = 0; i < 128; i++) {
        int off = 128 * k + 4 * (i % 16), v = i / 16 % 4;
        auto pick = [&](int h) { return digit(z[off + h], d); };
        int a = v == 0   ? pick(i / 64 * 64)
                : i < 64 ? pick(v) + pick(68 - v)
                         : pick(64 + v) - pick(4 - v);
        if (y[128 * (3 * k + d) + i] != a)
          return 3;
      }
  for (int j = 0; j < 512; j++) {
    int highK = (171 * (j + 510)) % 512;
    assert((3 * highK + 2) % 512 == j);
    long long n = 0, o = 0;
    for (int i = 0; i < 128; i++) {
      for (int p = 0; p < 2; p++) {
        long long a = twice[(highK + 512 * p) * 128 + i];
        n += a * a * (i % 4 ? 2 : 1);
      }
      if (j < 240 && !(j >= 192 && j < 232)) {
        int a = y[(3072 + j) * 128 + i];
        o += a * a;
      }
    }
    cout << n << ' ' << o << '\n';
  }
}
