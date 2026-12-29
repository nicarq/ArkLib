#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <thread>
#include <vector>
using namespace std;
namespace {
using Int = int64_t;
using Wide = __int128_t;
constexpr int bits = 54;
constexpr Int unit = Int(1) << bits;
int limit;

Int scaled(Wide x) { return Int(x >> bits); }
Int multiply(Int a, Int b) { return scaled(Wide(a) * b); }

using Slice = array<int8_t, 63>;
using Column = array<array<int, 4>, 3>;
using Row = array<int8_t, 128>;
array<array<Row, 512>, 12> witness;
array<Column, 65536> factors;
vector<Slice> cells;
vector<array<int, 2>> links;
struct Phase {
  Int a, b;
};
struct Block {
  Phase u[32][32];
};
struct Link {
  Int v[32][32];
};
Wide binom[129][32];
Int weight[32];
Int colex[32];
int cutoff[32];

void plan() {
  for (int n = 0; n <= 128; n++) {
    binom[n][0] = 1;
    if (n)
      for (int k = 1; k <= 31; k++)
        binom[n][k] = binom[n - 1][k] + binom[n - 1][k - 1];
  }
  for (int k = 0; k < 32; k++)
    weight[k] = Int((binom[63][k] * binom[63][31 - k]) >> (98 - bits));
  __uint128_t left = __uint128_t(1) << 98;
  for (int k = 31; k >= 1 && left; k--) {
    __uint128_t x = 1;
    int n = k;
    while (x * (n + 1) / (n + 1 - k) <= left) {
      x = x * (n + 1) / (n + 1 - k);
      n++;
    }
    cutoff[k] = n;
    colex[k] = Int(x >> (98 - bits));
    left -= x;
  }
  assert(left == 0 && cutoff[1] == 0 && cutoff[2] == 4 && cutoff[31] == 126);
  map<Slice, int> tags;
  map<array<int, 2>, int> pairs;
  for (int j = 0; j < 512; j++)
    for (int t = 0; t < 128; t++) {
      auto &col = factors[j * 128 + t];
      for (int h = 0; h < 6; h++) {
        int ids[2];
        for (int b = 0; b < 2; b++) {
          Slice s{};
          for (int i = 0; i < 63; i++) {
            int r = t - 63 * b - i;
            s[i] = witness[h][j][(r + 128) % 128] * (r >= 0 ? 1 : -1);
          }
          sort(s.begin(), s.end());
          auto [p, newtag] = tags.emplace(s, tags.size());
          if (newtag)
            cells.push_back(s);
          ids[b] = p->second;
        }
        for (int b = 0; b < 2; b++)
          col[h % 3][2 * (h / 3) + b] = ids[b];
      }
      for (auto &v : col)
        for (int b = 0; b < 2; b++) {
          array<int, 2> pair{v[b], v[b + 2]};
          auto [p, newlink] = pairs.emplace(pair, pairs.size());
          if (newlink)
            links.push_back(pair);
          v[b] = p->second;
        }
    }
}
void block(Block &out, const Slice &s, const Phase *f) {
  out.u[0][0] = {unit, 0};
  int n = 0;
  for (int i : s) {
    Phase z = f[i + 16];
    for (int k = min(++n, 31); k > 0; k--) {
      auto v = out.u[k - 1], w = out.u[k];
      for (int j = 0; j <= k; j++) {
        Phase p = j ? v[j - 1] : Phase{}, m = v[j];
        Wide real = Wide(z.a) * (p.a + m.a) - Wide(z.b) * (p.b - m.b);
        Wide imag = Wide(z.b) * (p.a - m.a) + Wide(z.a) * (p.b + m.b);
        int old = 2 * (n - k);
        w[j].a = scaled(Wide(unit) * old * w[j].a + k * real) / (2 * n);
        w[j].b = scaled(Wide(unit) * old * w[j].b + k * imag) / (2 * n);
      }
    }
  }
}
void pair_halves(Link &out, const Block &A, const Block &B) {
  Phase window[32][63];
  for (int k = 0; k <= 31; k++) {
    for (int t = -31; t <= 31; t++) {
      Phase z{};
      for (int j = 0; j <= k; j++)
        if (abs(2 * j - k + t) <= limit) {
          z.a += B.u[k][j].a;
          z.b += B.u[k][j].b;
        }
      window[k][t + 31] = z;
    }
  }
  for (int k = 0; k <= 31; k++)
    for (int l = 0; l <= 31; l++) {
      Wide s = 0;
      for (int j = 0; j <= k; j++) {
        auto p = A.u[k][j], q = window[l][2 * j - k + 31];
        s += Wide(p.a) * q.a - Wide(p.b) * q.b;
      }
      out.v[k][l] = scaled(s);
    }
}
Int join(const Link &a, const Link &b) {
  Wide z = 0;
  for (int k = 0; k <= 31; k++) {
    Wide v = 0;
    for (int l = 0; l <= 31; l++)
      v += Wide(weight[l]) * multiply(a.v[k][l], b.v[31 - k][31 - l]);
    z += Wide(weight[k]) * scaled(v);
  }
  return scaled(z);
}
Int suffix(const Row &x, int r, const Phase *f) {
  Int a[32] = {unit}, b[32] = {}, tail[32] = {};
  int k = 2;
  for (int i = 0; i <= 126; i++) {
    Int c = f[16 + x[(r - i + 128) % 128]].a;
    if (i == cutoff[k]) {
      b[k] = multiply(a[k], colex[k]);
      tail[k] = c;
      if (k == 31)
        break;
      k++;
    }
    for (int j = min(31, i + 1); j >= 1; j--)
      a[j] = ((i + 1 - j) * a[j] + j * multiply(c, a[j - 1])) / (i + 1);
  }
  Int z = 0;
  for (int j = 2; j <= 31; j++)
    z = b[j] + multiply(tail[j], z);
  return z;
}

void run(const Phase *f, int columns) {
  vector<Block> a(cells.size());
  vector<Link> b(links.size());
  auto each = [](int n, auto g) {
    vector<thread> v;
    for (int i = 0; i < 8; i++)
      v.emplace_back([i, n, g]() {
        for (int j = i * n / 8; j < (i + 1) * n / 8; j++)
          g(j);
      });
    for (auto &t : v)
      t.join();
  };
  each(cells.size(), [&](int j) { block(a[j], cells[j], f); });
  each(links.size(),
       [&](int j) { pair_halves(b[j], a[links[j][0]], a[links[j][1]]); });
  vector<Int> result(columns), marginal(columns);
  each(columns, [&](int j) {
    Int total = 0;
    for (int r = 0; r < 128; r++) {
      Int t = unit;
      for (int i = 6; i < 12; i++)
        t = multiply(t, suffix(witness[i][j], r, f));
      Int bare = t;
      for (int i = 0; i < 6; i++)
        bare = multiply(bare, suffix(witness[i][j], r, f));
      marginal[j] += bare;
      for (const auto &pair : factors[128 * j + r])
        t = multiply(t, join(b[pair[0]], b[pair[1]]));
      total += t;
    }
    result[j] = total;
  });
  for (auto y : result)
    cout << y << ' ';
  for (auto y : marginal)
    cout << y << ' ';
  cout << endl;
}
}

int main(int argc, char **argv) {
  assert(argc == 2);
  limit = atoi(argv[1]);
  assert(limit >= 4 && limit <= 8);
  ifstream in("third.i8", ios::binary);
  in.read(reinterpret_cast<char *>(&witness), 755712);
  assert(in.gcount() == 755712 && in.peek() == EOF);
  for (const auto &row : witness)
    for (const auto &cell : row)
      for (int v : cell)
        assert(-16 <= v && v <= 16);
  plan();
  int h;
  while (cin >> h) {
    Phase f[33];
    for (auto &z : f) {
      cin >> z.a >> z.b;
      assert(cin && abs(z.a) <= unit && abs(z.b) <= unit);
    }
    run(f, h ? 512 : 1);
  }
}
