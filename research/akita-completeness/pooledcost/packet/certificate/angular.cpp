#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using I = int64_t;
using L = __int128;
using Point = array<int, 4>;
constexpr I W = 1000000, S = 10000000;
constexpr int D = 9;
struct Pair {
  int p, q;
  I fee;
};
struct Term {
  Point a;
  I w;
};
I C[129][D], table[256];
Pair pairs[129][129];
int f(int z) {
  int x = ((z + 2056) / 16 + 8) % 16 - 8;
  return x * x;
}
int pos(int a) { return max(a, 0); }
struct Range {
  int u, h, r, s;
  vector<I> lim;
};
int main(int argc, char **argv) {
#ifdef NDEBUG
  return 1;
#endif
  assert(argc == 2);
  ifstream in(argv[1]);
  int K, N;
  in >> K >> N;
  vector<Point> keys(K);
  for (auto &a : keys) {
    for (int &x : a) {
      in >> x;
      assert(0 <= x && x < D);
    }
    assert(is_sorted(a.begin(), a.end()));
  }
  for (I &x : table) {
    in >> x;
    assert(abs(x) <= 100000000000000LL);
    x = (x + (x >= 0 ? 5000000 : -5000000)) / 10000000;
  }
  for (int i = 0; i <= 128; i++)
    for (int j = 0; j < D; j++)
      C[i][j] = table[(i * j) & 255];
  vector<Range> bins(N);
  for (auto &q : bins) {
    in >> q.u >> q.h >> q.r >> q.s;
    q.lim.resize(32 + 2 * K);
    for (I &x : q.lim) {
      in >> x;
      assert(abs(x) <= 128 * W);
    }
  }
  assert(in);
  int t, U, V, r, s;
  while (cin >> t >> U >> V >> r >> s) {
    assert(0 <= t);
    I weights[32]{}, total = 0, hinge[257]{};
    if (t < 128) {
      assert(t % 4 == 0);
      weights[t / 4] = 1;
    } else {
      int a = t % 100, b = t / 100 % 100, c = t / 10000;
      assert(1 <= a && a <= b && b < 32 && c <= 2);
      for (int i = a; i <= b; i++)
        weights[i] = c == 0   ? 1
                     : c == 1 ? i - a + 2
                              : (i - a + 2) * (i - a + 2);
    }
    for (int i = 0; i < 32; i++) {
      total += weights[i];
      for (int j = 0; j <= 256; j++)
        hinge[j] += weights[i] * pos(j - 8 * i);
    }
    assert(0 < total && total < 15000);
    I mu[32], mass = 0, norm = 0;
    for (I &x : mu) {
      cin >> x;
      assert(0 <= x && x <= 220 * W);
      mass += x;
    }
    vector<I> coeff(K);
    vector<Term> terms;
    for (int j = 0; j < K; j++) {
      I w;
      cin >> w;
      assert(abs(w) <= 220 * W);
      coeff[j] = w;
      norm += abs(w);
      if (!w)
        continue;
      Point p{0, 1, 2, 3};
      do {
        Point a;
        for (int i = 0; i < 4; i++)
          a[i] = keys[j][p[i]];
        terms.push_back({a, w});
      } while (next_permutation(p.begin(), p.end()));
    }
    assert(cin && mass + norm <= 220 * W);
    for (int i = 0; i <= 128; i++)
      for (int j = 0; j <= 128; j++) {
        Pair a{f(i) + f(j), f(-i) + f(-j), 0};
        for (int l = 0; l < 32; l++)
          a.fee += 6 * S * mu[l] * (pos(a.p - 4 * l) + pos(a.q - 4 * l));
        pairs[i][j] = a;
      }
    I best = INT64_MIN;
    Point arg{};
    for (int a = 0; a <= 128; a++)
      for (int b = a; b <= 128; b++) {
        L tmp[D][D]{};
        for (const auto &e : terms) {
          auto h = e.a;
          tmp[h[2]][h[3]] += (L)e.w * C[a][h[0]] * C[b][h[1]];
        }
        I T[D][D];
        for (int i = 0; i < D; i++)
          for (int j = 0; j < D; j++)
            T[i][j] = tmp[i][j] / (S * S);
        for (int c = b; c <= 128; c++) {
          I H[D]{};
          for (int i = 0; i < D; i++)
            for (int j = 0; j < D; j++)
              H[j] += T[i][j] * C[c][i];
          for (I &w : H)
            w /= S;
          auto p = pairs[b][c];
          for (int d = c; d <= 128; d++) {
            auto q = pairs[a][d];
            I h = (6 * (L)S * W * (hinge[p.p + q.p] + hinge[p.q + q.q]) +
                   total - 1) /
                      total -
                  p.fee - q.fee;
            for (int j = 0; j < D; j++)
              h -= H[j] * C[d][j];
            if (h > best) {
              best = h;
              arg = {a, b, c, d};
            }
          }
        }
      }
    I err = 96 * norm + (D * D + D) * S;
    I maxfee = INT64_MIN;
    int ix = -1;
    for (int i = 0; i < N; i++) {
      auto &q = bins[i];
      if (q.u >= V || q.h <= U || q.s <= r || q.r >= s)
        continue;
      I fee = 0;
      for (int j = 0; j < 32; j++)
        fee += mu[j] * q.lim[j];
      for (int j = 0; j < K; j++)
        fee += coeff[j] * q.lim[32 + 2 * j + (coeff[j] < 0)];
      if (fee > maxfee) {
        maxfee = fee;
        ix = i;
      }
    }
    assert(ix >= 0);
    cout << t << " " << U << " " << V << " " << r << " " << s << " " << best
         << " " << err << " " << maxfee << " " << ix;
    for (int x : arg)
      cout << " " << x;
    cout << endl;
  }
  assert(cin.eof());
}
