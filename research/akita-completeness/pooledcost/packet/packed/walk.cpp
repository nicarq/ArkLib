#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
using I = __int128;
using L = int64_t;
constexpr int A = 16384;
int d(int x) { return ((x + 10008) % 16) - 8; }
int sq(int x) { return x * x; }
void show(I q) {
  if (q >= 10)
    show(q / 10);
  cout << char(48 + q % 10);
}
int main() {
  int r;
  while (cin >> r) {
    assert(r == 12);
    int n = 31 * r;
    vector<L> w(n + 1);
    for (auto &x : w) {
      cin >> x;
      assert(x >= 0 && x <= 22400000000LL);
    }
    {
      constexpr int a = 4, joint = 1, scale = 2;
      vector<I> out(A);
      vector<vector<I>> v(n + 1, vector<I>(A));
      for (int c = max(0, n / 2 - 26); c <= min(n, n / 2 + 26); c++) {
        for (auto &z : v)
          fill(z.begin(), z.end(), 0);
        vector<int> lo(n + 1, A), hi(n + 1, -1);
        v[0][0] = 1;
        lo[0] = hi[0] = 0;
        for (int t = 0; t <= n; t++) {
          for (int h = min(t, c); h >= max(0, t - n + c); h--) {
            int x = a * (2 * (2 * h - t) - (2 * c - n)), y = d(x),
                z = d((x - y) / 16);
            int u = int(w[t] * (sq(z) + joint * sq(y)) / (scale * 100000000LL));
            bool prev = h > 0 && t > 0;
            if (prev && lo[h - 1] <= hi[h - 1]) {
              for (int j = lo[h - 1]; j <= hi[h - 1]; j++)
                v[h][j] += v[h - 1][j];
              lo[h] = min(lo[h], lo[h - 1]);
              hi[h] = max(hi[h], hi[h - 1]);
            }
            assert(lo[h] <= hi[h] && hi[h] + u < A);
            if (t > 120)
              for (int j = lo[h]; j <= hi[h]; j++)
                v[h][j] /= 2;
            if (u) {
              for (int j = hi[h]; j >= lo[h]; j--)
                v[h][j + u] = v[h][j];
              fill(v[h].begin() + lo[h], v[h].begin() + lo[h] + u, 0);
              lo[h] += u;
              hi[h] += u;
            }
          }
        }

        for (int j = 0; j < A; j++)
          out[j] += v[c][j];
      }
      I total = 0;
      for (auto u : out) {
        assert(u >= 0);
        total += u;
      }
      assert(total <= (I(1) << 120));
      cout << r << " " << a << " " << joint;
      for (int j = 0; j < A; j++)
        if (out[j]) {
          cout << " " << scale * j << " ";
          show(out[j]);
        }
      cout << endl;
    }
  }
}
