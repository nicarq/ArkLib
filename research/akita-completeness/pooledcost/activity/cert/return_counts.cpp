#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <map>
#include <utility>
#include <vector>

using Power = std::array<unsigned, 4>;
using Polynomial = std::map<Power, unsigned>;

struct Natural {
  std::array<uint64_t, 9> words{};

  bool zero() const {
    for (auto x : words)
      if (x)
        return false;
    return true;
  }

  void add(const Natural &other, unsigned scale) {
    __uint128_t carry = 0;
    for (unsigned i = 0; i < words.size(); ++i) {
      __uint128_t z = __uint128_t(other.words[i]) * scale + words[i] + carry;
      words[i] = uint64_t(z);
      carry = z >> 64;
    }
    assert(!carry);
  }
};

Polynomial site(unsigned b, bool strict) {
  Polynomial a;
  for (unsigned t = 0; t < 81; ++t) {
    int d = 0;
    unsigned u = t;
    Power p{};
    for (unsigned j = 0; j < 4; ++j) {
      int v = int(u % 3) - 1;
      p[j] = v != 0;
      u /= 3;
      d += v;
    }
    if ((strict && d == 0) || (!strict && unsigned(d + 4) % 4 == b))
      a[p]++;
  }
  return a;
}

Polynomial ordered(const Polynomial &a, unsigned n) {
  Polynomial out;
  out[{}] = 1;
  for (unsigned j = 0; j < n; ++j) {
    Polynomial next;
    for (const auto &[p, x] : out) {
      for (const auto &[v, y] : a) {
        Power z = p;
        for (unsigned k = 0; k < 4; ++k)
          z[k] += v[k];
        assert(!x || uint64_t(x) * y + next[z] < (uint64_t(1) << 32));
        next[z] += x * y;
      }
    }
    out.swap(next);
  }
  return out;
}

Polynomial equal(unsigned n) {
  auto a = ordered(site(0, false), n);
  for (auto [p, v] : ordered(site(2, false), n))
    a[p] += v;
  return a;
}

unsigned address(Power p) {
  return ((p[0] * 32 + p[1]) * 32 + p[2]) * 32 + p[3];
}

int main() {
  std::vector<Power> all;
  std::vector<unsigned> lookup(1 << 20);
  for (unsigned i = 0; i < 32; ++i)
    for (unsigned j = i; j < 32; ++j)
      for (unsigned k = j; k < 32; ++k)
        for (unsigned h = k; h < 32; ++h) {
          Power p{i, j, k, h};
          lookup[address(p)] = unsigned(all.size());
          all.push_back(p);
        }
  auto run = [&](const char *name,
                 std::vector<std::pair<Polynomial, unsigned>> plan) {
    std::vector<Natural> a(all.size());
    a[0].words[0] = 1;
    for (auto &[f, n] : plan) {
      for (unsigned t = 0; t < n; ++t) {
        std::vector<Natural> out(a.size());
        for (unsigned i = 0; i < all.size(); ++i)
          if (!a[i].zero()) {
            for (const auto &[p, w] : f) {
              Power b = all[i];
              for (unsigned j = 0; j < 4; ++j)
                b[j] += p[j];
              std::sort(b.begin(), b.end());
              if (b[3] < 32)
                out[lookup[address(b)]].add(a[i], w);
            }
          }
        a.swap(out);
      }
    }
    std::cout << name << " " << std::hex << std::setfill('0');
    for (int i = 8; i >= 0; --i)
      std::cout << std::setw(16) << a.back().words[i];
    std::cout << std::endl;
  };
  auto a = site(0, false);
  run("integer", {{site(0, true), 127}});
  run("mod4", {{a, 127}});
  run("packed", {{a, 32}, {equal(2), 48}});
  run("pair", {{a, 1}, {equal(2), 63}});
  run("quartet", {{a, 3}, {equal(4), 31}});
}
