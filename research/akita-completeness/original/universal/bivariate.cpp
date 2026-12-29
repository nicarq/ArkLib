#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

namespace {
using u = uint64_t;
constexpr u start = 1ULL << 30;
constexpr u stop = 2 * start;
struct Term {
  u m = 0;
  int e = 0;
};
u up(u x, int shift) {
  if (x == 0)
    return 0;
  if (shift >= 63)
    return 1;
  return ((x - 1) >> shift) + 1;
}
Term normalize(u x, int e) {
  if (!x)
    return {};
  assert(x >= start);
  int d = std::bit_width(x) - 31;
  u m = up(x, d);
  if (m == stop)
    return {start, e + d + 1};
  assert(start <= m && m < stop);
  return {m, e + d};
}
Term operator+(Term a, Term b) {
  if (!a.m)
    return b;
  if (!b.m)
    return a;
  if (a.e < b.e)
    std::swap(a, b);
  return normalize(a.m + up(b.m, a.e - b.e), a.e);
}
Term operator*(Term a, Term b) { return normalize(a.m * b.m, a.e + b.e); }
int side;
struct Table {
  std::vector<Term> terms;
  Table() : terms(side * side) {}
  Term &at(int i, int j) { return terms[i * side + j]; }
  const Term &at(int i, int j) const { return terms[i * side + j]; }
};
Table operator+(Table a, const Table &b) {
  for (int i = 0; i < side * side; ++i)
    a.terms[i] = a.terms[i] + b.terms[i];
  return a;
}
Table operator*(const Table &a, const Table &b) {
  Table z;
  for (int i = 0; i < side; ++i)
    for (int j = 0; j < side; ++j) {
      auto x = a.at(i, j);
      if (!x.m)
        continue;
      for (int p = i; p < side; ++p)
        for (int q = j; q < side; ++q) {
          z.at(p, q) = z.at(p, q) + x * b.at(p - i, q - j);
        }
    }
  return z;
}
Table scale(Table v) {
  for (int i = 0; i < side; ++i)
    for (int j = 0; j < side; ++j)
      v.at(i, j).e += i + j;
  return v;
}
Table power(Table v, int n) {
  assert(std::has_single_bit(unsigned(n)));
  while (n > 1) {
    v = v * v;
    n /= 2;
  }
  return v;
}
struct Parts {
  Table even, odd;
};
Parts merge(const Parts &a, const Parts &b) {
  return {a.even * b.even + a.odd * b.odd, a.even * b.odd + a.odd * b.even};
}
Parts combine(Parts a, int n) {
  assert(std::has_single_bit(unsigned(n)));
  while (n > 1) {
    a = merge(a, a);
    n /= 2;
  }
  return a;
}
Table cell(const Parts &letters, int period) {
  if (period <= 32) {
    Table v = power(combine(letters, period).even, 32 / period);
    Table w = scale(v);
    return (v * w) * (w * w);
  }
  assert(period == 128);
  Parts x = combine(letters, 32);
  Parts y = {scale(x.even), scale(x.odd)};
  return merge(merge(x, y), merge(y, y)).even;
}
void emit(const Table &v) {
  for (int k = 1; k < side; ++k) {
    auto x = v.at(k, k);
    std::cout << x.m << " " << x.e << " ";
  }
  std::cout << "\n";
}
void run(int period) {
  Parts letters;
  for (Table *t : {&letters.even, &letters.odd})
    for (auto &v : t->terms) {
      std::cin >> v.m >> v.e;
      assert(std::cin && (!v.m || (v.m >= start && v.m < stop)));
      assert(-2000 < v.e && v.e < 2000);
    }
  Table c = cell(letters, period);
  Table two = c * c, three = two * c;
  emit(c);
  emit(two);
  emit(three);
  emit(two * two);
  emit(three * three);
}
}
int main() {
  int count;
  std::cin >> side >> count;
  assert(side >= 2 && side <= 80 && count > 0);
  while (count--) {
    int period;
    std::cin >> period;
    assert(period >= 1 && period <= 128);
    run(period);
  }
}
