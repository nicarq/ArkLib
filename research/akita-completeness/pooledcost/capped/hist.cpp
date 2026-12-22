#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
using LL = long long;
using W = __int128_t;
constexpr int M = 44;
constexpr LL UNIT = 1000000000000LL;
using Table = array<LL, M * 8>;
using Rates = array<LL, M>;
Table powers[65][80];
struct Plan {
  int n, d, t;
  Rates coeff;
  W total = 0;
};
void compare(const Table &x, const Table &y, const Table &z,
             vector<Plan> &plans) {
  Rates values;
  W unit = W(UNIT) * UNIT;
  for (int j = 0; j < M; j++) {
    LL sum = 0;
    for (int k = 8 * j; k < 8 * j + 8; k++) {
      LL v = (W(x[k]) * y[k] * z[k] + unit - 1) / unit;
      sum += v * ((k % 8 < 4) ? 10000 : 19);
    }
    values[j] = (sum + 19999) / 20000;
  }
  for (auto &row : plans) {
    W t = 0;
    for (int k = 0; k < M; k++)
      t += W(values[k]) * row.coeff[k];
    row.total = max(row.total, t);
  }
}
int main() {
#ifdef NDEBUG
  return 2;
#endif
  ios::sync_with_stdio(false);
  for (auto &row : powers)
    for (auto &cell : row)
      for (auto &v : cell) {
        cin >> v;
        assert(v > 0 && v <= UNIT);
      }
  int n, d, cases, count;
  while (cin >> n >> d >> cases >> count) {
    vector<Plan> plans(count);
    for (auto &row : plans) {
      cin >> row.n >> row.d >> row.t;
      for (auto &f : row.coeff) {
        cin >> f;
        assert(f >= 0 && f < 100000000000LL);
      }
    }
    int seen = 0;
    for (int z = 0; z < cases; z++) {
      vector<int> ids[3];
      int powerset[3];
      for (int h = 0; h < 3; h++) {
        int r, k;
        cin >> k >> r;
        assert(k >= 0 && k <= 64);
        powerset[h] = k;
        for (int a = 0; a < r; a++) {
          int i;
          cin >> i;
          assert(i >= 0 && i < 80);
          ids[h].push_back(i);
        }
      }
      assert(powerset[0] + powerset[1] + powerset[2] == 64);
      for (int i : ids[0])
        for (int j : ids[1])
          for (int k : ids[2]) {
            compare(powers[powerset[0]][i], powers[powerset[1]][j],
                    powers[powerset[2]][k], plans);
            seen++;
          }
    }
    assert(cin && seen > 0);
    for (auto &row : plans)
      cout << n << " " << d << " " << row.n << " " << row.d << " " << row.t
           << " " << LL((row.total + UNIT - 1) / UNIT) << "\n";
  }
}
