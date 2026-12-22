#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <vector>
using namespace std;
using I = int64_t;
using L = __int128;
constexpr I mass = 1000000000, cap = 14336, step = 64, knot = 896;
constexpr I copies[] = {5, 4, 5, 5}, bits[] = {0, 224, 224, 0};
constexpr int segments = cap / step;
I grid[2][3456], p[4][14337];
struct Atom {
  I w, x;
};
using Atoms = vector<Atom>;
struct Policy {
  int lo, hi;
  I gap;
  array<I, 32> w;
};
struct Profile {
  Atoms x;
  vector<Policy> policies;
};
Atoms read_atoms(int n) {
  assert(n > 0);
  Atoms ans(n);
  I prev = 86016, total = 0;
  for (auto &a : ans) {
    cin >> a.w >> a.x;
    assert(a.x >= 0 && a.x <= prev && a.w > 0);
    prev = a.x;
    total += a.w;
  }
  assert(total == mass);
  return ans;
}
struct Mixture {
  Atoms joined;
  array<I, 33> y;
  Mixture(const Atoms &X, const Atoms &Y) {
    I wx = X[0].w, wy = Y[0].w;
    size_t i = 0, j = 0;
    while (i < X.size() && j < Y.size()) {
      I w = min(wx, wy);
      joined.push_back({w, X[i].x + Y[j].x});
      wx -= w;
      wy -= w;
      if (!wx && ++i < X.size())
        wx = X[i].w;
      if (!wy && ++j < Y.size())
        wy = Y[j].w;
    }
    assert(i == X.size() && j == Y.size());
    for (int r = 1; r <= 32; r++) {
      I u = 0;
      for (auto a : X)
        if (a.x >= r * knot)
          u += a.w;
      y[r] = Y.back().x;
      for (auto a : Y) {
        if (u < a.w) {
          y[r] = a.x;
          break;
        }
        u -= a.w;
      }
      if (r > 1)
        assert(y[r] >= y[r - 1]);
    }
  }
};
struct Segment {
  int lo, hi;
  vector<int> hull[4];
};
Segment tree[segments * 4];
void prepare(int key, int lo, int hi) {
  auto &t = tree[key];
  t.lo = lo;
  t.hi = hi;
  for (int k = 0; k < 4; k++) {
    auto &h = t.hull[k];
    for (int e = lo * step; e <= hi * step; e++) {
      while (h.size() > 1) {
        int a = h[h.size() - 2], b = h.back();
        if ((p[k][b] - p[k][a]) * (e - b) < (p[k][e] - p[k][b]) * (b - a))
          break;
        h.pop_back();
      }
      h.push_back(e);
    }
  }
  if (hi == lo + 1)
    return;
  int mid = (lo + hi) / 2;
  prepare(key * 2, lo, mid);
  prepare(key * 2 + 1, mid, hi);
}
I price(const Profile &profile, const Mixture &mix, int band, int slope,
        I tau) {
  auto guide = [&](int level) {
    int j = level / 50, u = level % 50;
    assert(j >= 0 && j + 1 < 3456);
    return (50 - u) * grid[band / 2][j] + u * grid[band / 2][j + 1];
  };
  auto phi = [&](int level) {
    I a = guide(level);
    return tau < 0 ? a : max(a, guide(level + cap) - 50 * tau);
  };
  auto base = [&](int i) {
    return bits[band] + copies[band] * (i * step + 1) - 1;
  };
  array<I, segments + 1> corrected;
  constexpr I den = 50 * mass;
  corrected.fill(-1);
  auto end = [&](int i) -> I {
    if (corrected[i] >= 0)
      return corrected[i];
    int b = base(i);
    L sum = 0;
    for (auto a : mix.joined)
      sum += (L)a.w * phi(b + a.x);
    array<I, 33> slope{};
    for (int r = 1; r <= 32; r++) {
      int x = b + r * knot + mix.y[r];
      slope[r] = phi(x) - phi(x - knot);
      assert(slope[r] >= slope[r - 1]);
    }
    array<I, 32> weight{};
    for (int r = 1; r <= 31; r++)
      weight[r] = slope[r + 1] - slope[r];
    array<L, 32> value{};
    auto it = profile.policies.begin();
    for (int r = 1; r <= 31; r++) {
      value[r] = value[r - 1];
      while (it != profile.policies.end() && it->hi == r) {
        I q = weight[it->lo] / it->w[it->lo];
        for (int h = it->lo + 1; h <= r; h++)
          q = min(q, weight[h] / it->w[h]);
        value[r] = max(value[r], value[it->lo - 1] + (L)q * it->gap);
        ++it;
      }
    }
    assert(it == profile.policies.end());
    L v = knot * sum - value[31];
    assert(v >= 0);
    return corrected[i] = (v + knot * den - 1) / (knot * den);
  };
  I best = numeric_limits<I>::lowest();
  auto scan = [&](auto &self, int key) -> void {
    auto &t = tree[key];
    int lo = t.lo * step, hi = t.hi * step, d = hi - lo;
    I a = end(t.lo), b = end(t.hi);
    auto &h = t.hull[band];
    int left = 0, right = (int)h.size() - 1;
    while (left < right) {
      int m = (left + right) / 2;
      int x = h[m], y = h[m + 1];
      if ((L)16 * (b - a) * (y - x) >
          (L)slope * copies[band] * (p[band][y] - p[band][x]) * d)
        left = m + 1;
      else
        right = m;
    }
    int e = h[left];
    auto exact = [&](int x, I v) {
      return 16 * v - slope * copies[band] * (p[band][x] - 1);
    };
    L v = (L)16 * ((L)(hi - e) * a + (L)(e - lo) * b) -
          (L)slope * copies[band] * (p[band][e] - 1) * d;
    I peak = (v + (v > 0 ? d - 1 : 0)) / d;
    best = max({best, exact(lo, a), exact(hi, b)});
    if (peak <= best)
      return;
    if (d == step) {
      best = peak;
      return;
    }
    int go = (e > (t.lo + t.hi) / 2 * step);
    self(self, key * 2 + go);
    self(self, key * 2 + 1 - go);
  };
  scan(scan, 1);
  return (best + (best > 0 ? 15 : 0)) / 16;
}
int main(int argc, char **argv) {
#ifdef NDEBUG
  return 1;
#endif
  assert(argc == 2);
  int sl = atoi(argv[1]);
  assert(sl >= 48 && sl <= 128);
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  for (auto &row : grid)
    for (auto &x : row)
      cin >> x;
  for (auto &row : p)
    for (auto &x : row)
      cin >> x;
  prepare(1, 0, segments);
  int h, nt;
  cin >> h >> nt;
  assert(h > 0 && nt > 0);
  vector<I> tau(nt);
  for (auto &x : tau)
    cin >> x;
  assert(tau[0] == 0);
  vector<Profile> profiles(h);
  for (auto &x : profiles) {
    int n, t;
    cin >> n >> t;
    x.x = read_atoms(n);
    for (auto a : x.x)
      assert(a.x <= 28672 && a.x % knot == 0);
    for (int i = 0; i < t; i++) {
      Policy z{};
      cin >> z.lo >> z.hi >> z.gap;
      assert(0 < z.lo && z.lo <= z.hi && z.hi <= 31 && z.gap > 0);
      for (int j = z.lo; j <= z.hi; j++) {
        cin >> z.w[j];
        assert(z.w[j] > 0);
      }
      x.policies.push_back(z);
    }
    sort(x.policies.begin(), x.policies.end(),
         [](auto &a, auto &b) { return a.hi < b.hi; });
  }

  int n, t, u, use, count;
  while (cin >> n >> t >> u >> use >> count) {
    auto Y = read_atoms(count);
    assert(cin);
    int slots = use ? nt : 1;
    vector<array<I, 4>> prices(slots);
    for (auto &v : prices)
      v.fill(numeric_limits<I>::lowest());
    for (auto &x : profiles) {
      Mixture mix(x.x, Y);
      for (int i = 0; i < 4; i++)
        for (int j = 0; j < slots; j++) {
          auto &d = prices[j][i];
          d = max(d, price(x, mix, i, sl, use ? tau[j] * cap : -1));
        }
    }
    for (int j = 0; j < slots; j++) {
      cout << n << " " << t << " " << u << " " << sl << " " << tau[j];
      for (I v : prices[j])
        cout << " " << v;
      cout << "\n";
    }
  }
  assert(cin.eof());
}
