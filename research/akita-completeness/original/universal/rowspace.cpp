#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#ifdef NDEBUG
#error assertions_required
#endif

using Word = uint64_t;
using Wide = unsigned __int128;
using Field = std::array<Word, 64>;
using Cell = std::array<int8_t, 128>;
constexpr Word q = (Word{1} << 32) - 99;
constexpr Word root = 983270775;
static_assert(root * root % q == q - 1);
constexpr std::array<int, 8> rows = {12, 13, 17, 18, 19, 20, 21, 22};
using Matrix = std::array<std::array<Cell, rows.size()>, rows.size()>;

Field multiply(const Field &a, const Field &b, Word sign) {
  std::array<Wide, 128> p{};
  for (int i = 0; i < 64; ++i)
    for (int j = 0; j < 64; ++j)
      p[i + j] += a[i] * b[j];
  Field r{};
  for (int i = 0; i < 64; ++i)
    r[i] = (p[i] + sign * p[64 + i]) % q;
  return r;
}

Field project(const Cell &v, Word sign) {
  Field y{};
  for (int i = 0; i < 64; ++i)
    y[i] = (Word(v[i] + int64_t(q)) + sign * Word(v[i + 64] + 128) +
            (q - sign) * 128) %
           q;
  return y;
}

bool regular(const Matrix &a, Word sign) {
  std::array<std::array<Field, rows.size()>, rows.size()> m{};
  for (size_t i = 0; i < rows.size(); ++i)
    for (size_t j = 0; j < rows.size(); ++j)
      m[i][j] = project(a[i][j], sign);
  for (size_t j = 0; j < rows.size(); ++j) {
    size_t k = j;
    while (k < rows.size() && m[k][j] == Field{})
      ++k;
    if (k == rows.size())
      return false;
    std::swap(m[k], m[j]);
    for (size_t i = j + 1; i < rows.size(); ++i)
      for (size_t l = j + 1; l < rows.size(); ++l) {
        auto x = multiply(m[i][l], m[j][j], sign);
        auto y = multiply(m[i][j], m[j][l], sign);
        for (int u = 0; u < 64; ++u)
          m[i][l][u] = (x[u] + q - y[u]) % q;
      }
  }
  return true;
}

void self_test() {
  Matrix a{};
  for (size_t j = 0; j < rows.size(); ++j)
    a[j][rows.size() - j - 1][127] = 1;
  for (Word s : {root, q - root}) {
    assert(regular(a, s));
    auto v = a;
    v[0] = v[1];
    assert(!regular(v, s));
    Cell x{};
    x[63] = 1;
    Cell y{};
    y[1] = 1;
    Cell z{};
    z[64] = 1;
    assert(multiply(project(x, s), project(y, s), s) == project(z, s));
    Field minus_one{};
    minus_one[0] = q - 1;
    assert(multiply(project(z, s), project(z, s), s) == minus_one);
  }
}

int main() {
  self_test();
  for (std::string line; std::getline(std::cin, line);) {
    std::ifstream file(line, std::ios::binary);
    assert(file);
    Matrix a{};
    for (size_t j = 0; j < rows.size(); ++j) {
      file.seekg(rows[j] * 1024 * 128);
      file.read(reinterpret_cast<char *>(&a[j]), sizeof(a[j]));
      assert(file);
    }
    std::cout << (regular(a, root) && regular(a, q - root)) << ' ' << line
              << '\n';
  }
}
