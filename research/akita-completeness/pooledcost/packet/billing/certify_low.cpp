#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <tuple>
#include <vector>
using namespace std;
using I = int64_t;
using Q = array<int, 4>;
constexpr I D = 1000000000;
I up(I n, I d) { return (n + d - 1) / d; }
I prod(I x, I y) { return up(x * y, D); }
struct Label {
  Q k;
  int mult;
};
using Orbit = vector<Label>;
struct Candidate {
  vector<pair<int, I>> w;
  vector<I> top;
};
I factor[16];
I oriented(Q e) {
  I a = D, b = D;
  for (int i : e) {
    a = prod(a, factor[i & 15]);
    b = prod(b, factor[(i + 8) & 15]);
  }
  return max(a, b);
}
I cost(Q p, Q k) {
  auto [a, b, c, d] = p;
  auto [w, x, y, z] = k;
  return oriented({w * a + x * b + y * c + z * d, w * b + x * c + y * d - z * a,
                   w * c + x * d - y * a - z * b,
                   w * d - x * a - y * b - z * c});
}
bool representative(Q p) {
  Q u = p;
  for (int i = 0; i < 8; i++) {
    u = {u[1], u[2], u[3], (-u[0]) & 15};
    if (u < p)
      return false;
    reverse(u.begin(), u.end());
    if (u < p)
      return false;
    reverse(u.begin(), u.end());
  }
  return true;
}
int main() {
#ifdef NDEBUG
  return 1;
#endif
  ios::sync_with_stdio(false);
  int modes, sets;
  cin >> modes >> sets;
  for (auto &x : factor) {
    cin >> x;
    assert(0 <= x && x <= D);
  }
  vector<Orbit> labels(modes);
  for (auto &s : labels) {
    int n;
    cin >> n;
    s.resize(n);
    int total = 0;
    for (auto &l : s) {
      for (auto &x : l.k)
        cin >> x;
      cin >> l.mult;
      assert(l.mult > 0);
      total += l.mult;
    }
    assert(total == 384);
  }
  for (int group = 0; group < sets; group++) {
    int A, B, h, r;
    cin >> A >> B >> h >> r;
    vector<int> levels(h);
    for (auto &x : levels)
      cin >> x;
    assert(A == 1 && B >= 0 && B <= 3 && levels.front() == 0 &&
           levels.back() <= 384 && is_sorted(levels.begin(), levels.end()));
    vector<Candidate> checks(r);
    vector<int> used(modes);
    for (auto &q : checks) {
      q.top.resize(h * 25);
      I total = 0;
      for (int j = 0; j < modes; j++) {
        I w;
        cin >> w;
        if (w) {
          q.w.emplace_back(j, w);
          used[j] = 1;
          total += w;
        }
        assert(w >= 0);
      }
      assert(total <= 180000000);
    }
    assert(cin);
    vector<I> value(modes * h);
    int count = 0;
    for (int bits = 0; bits < 65536; bits++) {
      int div = 0, tmp = bits, n = 0, jj = 0;
      Q p{};
      for (int &x : p) {
        x = tmp & 15;
        tmp >>= 4;
        n += x & 1;
        jj += int(x % 4 == 2);
        div += A * (x & 1) + B * (x % 4 == 2);
      }
      if (!div || !representative(p))
        continue;
      ++count;
      for (int k = 0; k < modes; k++)
        if (used[k]) {
          auto row = value.begin() + k * h;
          fill_n(row, h, 0);
          for (auto &l : labels[k]) {
            I a = cost(p, l.k), prev = D, last = 0, next = a;
            for (int j = 0; j < h; j++) {
              I b = levels[j] / div, t = levels[j] % div;
              while (last < b && prev > next) {
                prev = next;
                next = prod(next, a);
                ++last;
              }
              if (prev == next)
                last = b;
              row[j] += l.mult * up((div - t) * prev + t * next, div);
            }
          }
          for (int j = 0; j < h; j++)
            row[j] = 606001 + up(999394 * row[j], 384000000);
        }
      vector<I> sums(h);
      for (auto &q : checks) {
        fill(sums.begin(), sums.end(), 0);
        for (auto [k, w] : q.w)
          for (int j = 0; j < h; j++)
            sums[j] += w * value[k * h + j];
        for (int j = 0; j < h; j++) {
          auto &v = q.top[(5 * n + jj) * h + j];
          v = max(v, sums[j]);
        }
      }
    }
    cerr << A << " " << B << " profiles " << count << " witnesses " << r
         << " modes " << accumulate(used.begin(), used.end(), 0) << "\n";
    for (auto &q : checks) {
      cout << A << " " << B;
      for (I z : q.top)
        cout << " " << z;
      cout << "\n";
    }
  }
}
