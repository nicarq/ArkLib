#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <gmp.h>
#include <iostream>
#include <map>
#include <string>
#include <vector>
#ifdef NDEBUG
#error assertions_required
#endif
using Word = uint64_t;
using Wide = unsigned __int128;
constexpr Word q = (Word{1} << 32) - 99;
constexpr Word root = 983270775;
static_assert(root * root % q == q - 1);
constexpr size_t d = 1024;
constexpr size_t limbs = 10 * d / 8;
static_assert(std::endian::native == std::endian::little);
static_assert(sizeof(mp_limb_t) == 8 && GMP_NAIL_BITS == 0);
using Field = std::array<mp_limb_t, limbs>;
using Polynomial = std::array<mp_limb_t, 2 * limbs>;
using Raw = std::vector<int8_t>;
using Matrix = std::vector<std::vector<Field>>;

void put(Field &v, size_t i, Word x) {
  assert(x < q && i < d);
  std::memcpy(reinterpret_cast<char *>(v.data()) + 10 * i, &x, 8);
}

Word get(const Polynomial &v, size_t i) {
  Wide x = 0;
  std::memcpy(&x, reinterpret_cast<const char *>(v.data()) + 10 * i, 10);
  assert(x < (Wide{1} << 74));
  Word folded = static_cast<uint32_t>(x) + 99 * Word(x >> 32);
  return folded % q;
}

Field entry(const Field &a, const Field &b, const Field &c, const Field &e,
            Word sign) {
  Polynomial x{}, y{};
  mpn_mul_n(x.data(), a.data(), b.data(), limbs);
  mpn_mul_n(y.data(), c.data(), e.data(), limbs);
  Field r{};
  for (size_t j = 0; j < d; ++j) {
    Word lo = get(x, j) + q - get(y, j);
    Word hi = (get(x, j + d) + q - get(y, j + d)) % q;
    put(r, j, (lo + sign * hi) % q);
  }
  return r;
}

bool regular(Matrix &m, Word sign) {
  for (size_t j = 0; j < m.size(); ++j) {
    size_t k = j;
    while (k < m.size() && m[k][j] == Field{})
      ++k;
    if (k == m.size())
      return false;
    std::swap(m[k], m[j]);
    for (size_t i = j + 1; i < m.size(); ++i)
      for (size_t l = j + 1; l < m.size(); ++l)
        m[i][l] = entry(m[i][l], m[j][j], m[i][j], m[j][l], sign);
  }
  return true;
}

Raw collect(const std::string &name) {
  std::ifstream file(name, std::ios::binary);
  assert(file);
  std::vector<int32_t> z(2560 * 2048);
  file.read(reinterpret_cast<char *>(z.data()), z.size() * sizeof(int32_t));
  assert(file && file.peek() == std::char_traits<char>::eof());
  Raw out;
  out.reserve((25 * 25 + 24 * 24) * d * 2);
  for (auto [start, n] : {std::pair{12, 25}, std::pair{36, 24}}) {
    for (int t = start; t < start + n; ++t)
      for (int j = 0; j < n; ++j) {
        int pos = 256 * t + j;
        for (int k = 0; k < 2048; ++k) {
          int x = z[2048 * (pos / 6) + k];
          assert(x >= -149796 && x <= 112347);
          for (int l = 0; l < pos % 6; ++l)
            x = (x + 4) >> 3;
          out.push_back(((x + 4) & 7) - 4);
        }
      }
  }
  return out;
}

bool certify(const Raw &raw) {
  if (std::all_of(raw.begin(), raw.end(), [](auto x) { return x == 0; }))
    return false;
  for (Word sign : {root, q - root}) {
    size_t pos = 0;
    for (int n : {25, 24}) {
      Matrix m(n, std::vector<Field>(n));
      for (auto &row : m)
        for (auto &a : row) {
          for (size_t k = 0; k < d; ++k) {
            Word lo = raw[pos + k] + int64_t(q);
            Word hi = raw[pos + k + d] + 4;
            put(a, k, (lo + sign * hi + (q - sign) * 4) % q);
          }
          pos += 2 * d;
        }
      if (!regular(m, sign))
        return false;
    }
    assert(pos == raw.size());
  }
  return true;
}

void self_test() {
  Field a{}, b{}, c{}, e{};
  put(a, d - 1, q - 1);
  put(b, 1, 1);
  for (Word sign : {root, q - root}) {
    Field s{};
    put(s, 0, q - sign);
    assert(entry(a, b, c, e, sign) == s);
    assert(entry(a, b, b, a, sign) == Field{});
    Field v{}, x{}, y{};
    for (size_t k = 0; k < d; ++k) {
      put(v, k, q - 1);
      put(x, k, ((k + 1) + sign * (d - k - 1)) % q);
      put(y, k, (q - ((k + 1) + sign * (d - k - 1)) % q) % q);
    }
    assert(entry(v, v, c, e, sign) == x);
    assert(entry(c, e, v, v, sign) == y);
    Matrix m = {{a, b}, {a, b}};
    assert(!regular(m, sign));
    m = {{c, b}, {a, c}};
    assert(regular(m, sign));
  }
}

int main() {
  self_test();
  std::map<Raw, bool> cache;
  for (std::string line; std::getline(std::cin, line);) {
    auto raw = collect(line);
    auto [it, fresh] = cache.try_emplace(std::move(raw), false);
    if (fresh)
      it->second = certify(it->first);
    std::cout << it->second << ' ' << cache.size() << ' ' << line << std::endl;
  }
}
