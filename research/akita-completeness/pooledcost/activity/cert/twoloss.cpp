#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>

using N = __uint128_t;
using State = std::array<N, 66>;
using Profile = std::array<unsigned, 8>;
using Row = std::array<std::array<N, 7>, 3>;

N read() {
  std::string s;
  std::cin >> s;
  N x = 0;
  for (char c : s) {
    assert(c >= '0' && c <= '9');
    assert(x < (N(1) << 120));
    x = x * 10 + (c - '0');
  }
  assert(x < (N(1) << 125));
  return x;
}

void print(N v) {
  if (v >= 10)
    print(v / 10);
  std::cout << char('0' + v % 10);
}

int main() {
  unsigned n, m;
  std::cin >> n >> m;
  std::vector<Row> rows(n);
  for (auto &x : rows)
    for (auto &a : x)
      for (auto &v : a)
        v = read();
  std::vector<Profile> lists(m);
  for (auto &group : lists)
    for (auto &x : group) {
      std::cin >> x;
      assert(x < n);
    }
  assert(std::cin);
  for (unsigned j = 0; j < 7; ++j) {
    State best{};
    for (const auto &group : lists) {
      State table{};
      unsigned up = 0;
      for (auto x : group) {
        const auto &row = rows[x];
        const N a = row[0][j], b = row[1][j], c = row[2][j];
        const unsigned k = up ? 8 : 9;
        for (int t = int(up + k); t >= 0; --t) {
          unsigned i = unsigned(t);
          N v = i <= up ? table[i] + a : 0;
          if (i >= 2 && i - 2 <= up)
            v = std::max(v, table[i - 2] + b);
          if (i >= k)
            v = std::max(v, table[i - k] + c);
          table[i] = v;
        }
        up += k;
      }
      for (unsigned i = 0; i <= 65; ++i)
        best[i] = std::max(best[i], table[i]);
    }
    for (int i = 64; i >= 0; --i)
      best[i] = std::max(best[i], best[i + 1]);
    for (auto v : best) {
      print(v);
      std::cout << ' ';
    }
    std::cout << '\n';
  }
}
