#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

#ifdef NDEBUG
#error assertions_required
#endif

using std::array;
using std::vector;
using scalar = uint64_t;
constexpr scalar q = (scalar{1} << 32) - 99;

struct Prime {
  scalar x = 0;
  Prime() = default;
  explicit Prime(int64_t n) : x((n % int64_t(q) + q) % q) {}
  bool operator==(const Prime &) const = default;
  Prime operator+(Prime b) const { return Prime(x + b.x); }
  Prime operator-(Prime b) const { return Prime(x + q - b.x); }
  Prime operator*(Prime b) const { return Prime(x * b.x % q); }
  Prime inv() const {
    assert(x);
    Prime r(1), t(*this);
    for (auto i = q - 2; i; i /= 2) {
      if (i & 1)
        r = r * t;
      t = t * t;
    }
    return r;
  }
};

struct Quad {
  Prime a, b;
  bool operator==(const Quad &) const = default;
  Quad operator+(Quad v) const { return {a + v.a, b + v.b}; }
  Quad operator-(Quad v) const { return {a - v.a, b - v.b}; }
  Quad operator*(Prime v) const { return {a * v, b * v}; }
  Quad operator*(Quad v) const {
    return {a * v.a + Prime(2) * b * v.b, a * v.b + b * v.a};
  }
  Quad twist() const { return {a + a + b + b, a + b + b}; }
  Quad inv() const {
    Prime r = (a * a - Prime(2) * b * b).inv();
    return {a * r, (Prime{} - b) * r};
  }
};

struct K {
  Quad a, b;
  bool operator==(const K &) const = default;
  K operator+(K v) const { return {a + v.a, b + v.b}; }
  K operator-(K v) const { return {a - v.a, b - v.b}; }
  K operator*(Prime v) const { return {a * v, b * v}; }
  K operator*(const K &v) const {
    Quad ac = a * v.a, bd = b * v.b;
    return {ac + bd.twist(), (a + b) * (v.a + v.b) - ac - bd};
  }
  K inv() const {
    const auto u = (a * a - (b * b).twist()).inv();
    return {a * u, (Quad{} - b) * u};
  }
  static K one() { return {{Prime(1), {}}, {}}; }
};

using Matrix = array<array<K, 10>, 8>;
K minor(Matrix m, int first) {
  K v = K::one();
  for (int i = 0; i < 8; ++i) {
    const int col = first + i;
    int k = i;
    while (k < 8 && m[k][col] == K{})
      ++k;
    if (k == 8)
      return {};
    if (k != i) {
      std::swap(m[k], m[i]);
      v = K{} - v;
    }
    v = v * m[i][col];
    if (i == 7)
      break;
    const auto inv = m[i][col].inv();
    for (int r = i + 1; r < 8; ++r) {
      const auto t = m[r][col] * inv;
      for (int c = col + 1; c < first + 8; ++c)
        m[r][c] = m[r][c] - t * m[i][c];
    }
  }
  return v;
}

using Poly = vector<K>;

void trim(Poly &p) {
  while (!p.empty() && p.back() == K{})
    p.pop_back();
}

Poly interpolate(Poly f) {
  for (int step = 1; step < int(f.size()); ++step) {
    const auto inv = Prime(step).inv();
    for (int j = int(f.size()) - 1; j >= step; --j)
      f[j] = (f[j] - f[j - 1]) * inv;
  }
  Poly p;
  for (int i = int(f.size()) - 1; i >= 0; --i) {
    p.push_back({});
    for (int j = int(p.size()) - 1; j >= 1; --j)
      p[j] = p[j - 1] - p[j] * Prime(i);
    p[0] = f[i] - p[0] * Prime(i);
  }
  trim(p);
  return p;
}

bool coprime(Poly a, Poly b) {
  while (!b.empty()) {
    auto inv = b.back().inv();
    while (a.size() >= b.size()) {
      auto t = a.back() * inv;
      for (size_t j = 0; j < b.size(); ++j)
        a[a.size() - b.size() + j] = a[a.size() - b.size() + j] - t * b[j];
      trim(a);
    }
    a.swap(b);
  }
  return a.size() == 1;
}

using Cell = array<int8_t, 128>;
using Row = array<Cell, 1024>;

K read_lane(const Cell &x, int t, int side) {
  auto get = [&](int j) {
    if (!j)
      return int(x[t + 64 * side]);
    int left = x[t + (side ? 4 - j : j) * 16];
    int right = x[t + 64 + (side ? j : 4 - j) * 16];
    int v = left + (side ? right : -right);
    assert(v % 2 == 0);
    return v / 2;
  };
  return {{Prime(get(0)), Prime(get(2))},
          {Prime(get(1) - get(3)), Prime(get(3))}};
}

bool group(const Row &x, int first_bank) {
  array<Matrix, 10> sums{};
  for (int k = 0; k < 8; ++k) {
    array<K, 1024> values;
    for (int i = 0; i < 1024; ++i)
      values[i] = read_lane(x[i], first_bank + k / 2, k % 2);
    for (int j = 0; j < 10; ++j)
      for (int i = 0; i < 1024; ++i)
        if (!(i & (1 << j))) {
          const auto u = (values[i + (1 << j)] - values[i]) * Prime(j + 1);
          values[i] = values[i] + u;
          values[i + (1 << j)] = values[i + (1 << j)] + u;
        }
    for (int j = 0; j < 10; ++j)
      for (int i = 0; i < 1024; ++i)
        if (!(i & (1 << j))) {
          auto &a = sums[std::popcount(unsigned(i))][k][j];
          a = a + values[i + (1 << j)] - values[i];
        }
  }
  Poly a, b;
  for (int t = 0; t <= 65; ++t) {
    Matrix m{};
    for (int d = 0; d <= 9; ++d) {
      Prime u(1);
      for (int l = 0; l < 9; ++l)
        u = u * Prime(l < d ? t : 1 - t);
      for (int i = 0; i < 8; ++i)
        for (int j = 0; j < 10; ++j)
          m[i][j] = m[i][j] + sums[d][i][j] * u;
    }
    a.push_back(minor(m, 0));
    b.push_back(minor(m, 2));
  }
  a = interpolate(a);
  b = interpolate(b);
  return std::max(a.size(), b.size()) == 66 && coprime(a, b);
}

int valid(const Row &x) {
  if (x == Row{})
    return 2;
  for (int i = 0; i < 16; i += 4)
    if (!group(x, i))
      return 0;
  return 1;
}

void selftest() {
  const auto one = K::one();
  for (int i = 0; i < 4; ++i)
    for (int j = 0; j < 4; ++j) {
      Cell x{};
      auto basis = [&x](int k) {
        x = {};
        x[k * 16] = 1;
        if (k)
          x[(8 - k) * 16] = -1;
        assert(read_lane(x, 0, 1) == K{});
        return read_lane(x, 0, 0);
      };
      const K a = basis(i), b = basis(j);
      K v;
      if (i == 0 || j == 0)
        v = basis(i + j);
      else {
        v = basis(std::abs(i - j)) * Prime(i == j ? 2 : 1);
        if (i + j < 4)
          v = v + basis(i + j);
        if (i + j > 4)
          v = v - basis(8 - i - j);
      }
      assert(a * b == v && a * a.inv() == one);
    }
  Poly f;
  for (int i = 0; i <= 65; ++i) {
    auto s = one;
    for (int j = 0; j < 65; ++j)
      s = s * Prime(i);
    f.push_back(s);
  }
  const auto p = interpolate(f);
  assert(p.size() == 66 && p.back() == one &&
         std::count(p.begin(), p.end(), K{}) == 65);
  assert(!coprime(p, {{}, one}) && coprime(p, {one, one}));
  Matrix m{};
  for (int i = 0; i < 8; ++i)
    m[i][i] = one;
  assert(minor(m, 0) == one && minor(m, 2) == K{});
  std::swap(m[0], m[5]);
  assert(minor(m, 0) == K{} - one);
  Row x{};
  assert(valid(x) == 2);
  x[0][0] = 1;
  assert(valid(x) == 0);
  uint64_t state = 17;
  for (auto &cell : x) {
    auto digit = [&state]() {
      state = (48271 * state) % 2147483647;
      return int(state % 16) - 8;
    };
    for (int t = 0; t < 16; ++t) {
      cell[t] = digit();
      cell[64 + t] = digit();
      for (int j = 1; j < 4; ++j) {
        int a = digit(), b = digit();
        cell[t + j * 16] = a + b;
        cell[t + (8 - j) * 16] = b - a;
      }
    }
  }
  assert(valid(x) == 1);
}

int main(int argc, char **argv) {
  selftest();
  static_assert(sizeof(Row) == 131072);
  for (int i = 1; i < argc; ++i) {
    Row x{};
    std::ifstream in(argv[i], std::ios::binary);
    assert(in);
    std::string flags;
    for (int r = 0; r < 30; ++r) {
      x = {};
      auto need = r == 29 ? 840 : 1024;
      in.read(reinterpret_cast<char *>(&x), need * 128);
      assert(in);
      flags += char('0' + valid(x));
    }
    assert(in.peek() == std::char_traits<char>::eof());
    std::cout << flags << " " << argv[i] << std::endl;
  }
}
