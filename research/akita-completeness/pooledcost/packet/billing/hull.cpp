#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using I = int64_t;
using L = __int128;
struct Position {
  int i, j;
  L x;
};
struct Plane {
  L a, b, c;
  int d;
};
constexpr int cells = 8385;
constexpr I upper = 181000000000000000LL;
int key(int n, int j) { return (259 - n) * n / 2 + j; }
L ceilRatio(L a, int d) {
  assert(a >= 0 && d > 0);
  return (a + d - 1) / d;
}
int main() {
#ifdef NDEBUG
  return 1;
#endif
  ios::sync_with_stdio(false);
  int A, B;
  while (cin >> A >> B) {
    assert(A == 1 && (B == 0 || B == 2 || B == 3));
    int bound = 128 * max(A, B);
    vector<int> grid;
    for (int i = 0; i < bound; i += i < 192 ? 4 : 16)
      grid.push_back(i);
    grid.push_back(bound);
    vector<vector<I>> q(25, vector<I>(grid.size()));
    for (auto &v : q)
      for (auto &x : v) {
        cin >> x;
        assert(0 <= x && x <= upper);
      }
    assert(cin);
    array<I, cells> val;
    val.fill(upper);
    val[0] = 0;
    if (B == 0)
      for (int j = 0; j <= 128; j++)
        val[j] = 0;
    for (int T = 1; T <= bound; T++) {
      int z = lower_bound(grid.begin(), grid.end(), T) - grid.begin();
      int a = grid[z - 1], b = grid[z];
      vector<Position> P;
      L maximum = 0;
      for (int i = 0; i <= 4; i++)
        for (int j = 0; i + j <= 4; j++) {
          auto &r = q[5 * i + j];
          L v = ceilRatio(L(b - T) * r[z - 1] + L(T - a) * r[z], b - a);
          P.push_back({i, j, v * (i + B * j)});
          maximum = max(maximum, v);
        }
      vector<Plane> planes{{maximum, B * maximum, 0, 1}};
      for (Position p : P)
        for (Position u : P)
          for (Position v : P) {
            if (u.i <= p.i || v.i < p.i || (v.i == p.i && v.j <= p.j))
              continue;
            int d = (u.i - p.i) * (v.j - p.j) - (v.i - p.i) * (u.j - p.j);
            if (!d)
              continue;
            L a = (u.x - p.x) * (v.j - p.j) - (v.x - p.x) * (u.j - p.j);
            L b = (v.x - p.x) * (u.i - p.i) - (u.x - p.x) * (v.i - p.i);
            if (d < 0) {
              a = -a;
              b = -b;
              d = -d;
            }
            L c = p.x * d - a * p.i - b * p.j;
            if (c < 0)
              continue;
            bool ok = true;
            for (auto t : P)
              if (a * t.i + b * t.j + c < t.x * d) {
                ok = false;
                break;
              }
            if (ok)
              planes.push_back({a, b, c, d});
          }
      for (int j = 0; j <= 128; j++) {
        int n = T - B * j;
        if (n < 0 || n + j > 128)
          continue;
        int r = key(n, j);
        assert(r < cells && val[r] == upper);
        for (auto p : planes) {
          L v = ceilRatio(p.a * n + p.b * j + p.c * 32, p.d * T);
          if (v < val[r])
            val[r] = I(v);
        }
      }
    }
    cout << A << " " << B;
    for (auto v : val) {
      assert(v < upper);
      cout << " " << v;
    }
    cout << "\n";
  }
  assert(cin.eof());
}
