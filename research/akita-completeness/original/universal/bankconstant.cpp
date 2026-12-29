#include <cassert>
#ifdef NDEBUG
#error assertions_required
#endif
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using ll = long long;
const ll q = 4294967197;
int B[8] = {14336, 28672, 43008, 56294, 67396, 77658, 87353, 96642};
ll inv(ll a, ll p) { return a <= 1 ? a : p - p / a * inv(p % a, p) % p; }
using U = array<int, 8>;
using V = array<int, 4>;
vector<U> grid(int n, int k) {
  vector<U> z(n);
  ll u = inv(n, q);
  if (u * n % q != 1)
    abort();
  for (int r = 0; r < n; r++) {
    ll t = u * r % q, hi = (q + 98) / 15 * 7;
    assert(k < q / 4);
    for (int shift = -1; shift <= 1; shift++) {
      ll l = max(t + q * shift - k, hi + 1 - q), h = min(t + q * shift + k, hi);
      if (l > h)
        continue;
      for (int i = 0; i < 8; i++) {
        if (h - l >= 15)
          z[r][i] = 64;
        else
          for (ll j = l; j <= h; j++)
            z[r][i] =
                max(z[r][i], int(((j + 8) & 15) - 8) * int(((j + 8) & 15) - 8));
        l = (l + 8) >> 4;
        h = (h + 8) >> 4;
      }
    }
  }
  return z;
}
int norm(V p) {
  auto [a, b, c, d] = p;
  int t = a * a + 2 * (c * c - b * b - d * d),
      u = 2 * a * c - b * b - 2 * b * d + d * d;
  return abs(t * t - 2 * u * u);
}
V mul(V x, V y) {
  auto [a, b, c, d] = x;
  auto [i, j, k, l] = y;
  return {a * i + 2 * (b * j + c * k + d * l),
          b * i + (a + c) * j + (b + d) * k + c * l,
          c * i + (b + d) * j + a * k + (b - d) * l,
          d * i + c * j + (b - d) * k + (a - c) * l};
}
V adj(V x) {
  auto [a, b, c, d] = x;
  int t = a * a + 2 * (c * c - b * b - d * d),
      u = 2 * a * c - b * b - 2 * b * d + d * d;
  return mul({a, -b, c, -d}, {t, 0, -u, 0});
}
#include <map>
#include <set>
vector<V> frac(V x) {
  int n = norm(x);
  set<V> S;
  vector<V> p = {{}};
  S.insert(V{});
  V c = adj(x);
  V d = mul(x, c);
  if (abs(d[0]) != n || d[1] || d[2] || d[3])
    abort();
  for (int i = 0; i < 4; i++) {
    V v = {};
    v[i] = 1;
    v = mul(c, v);
    for (int l = 0; l < (int)p.size(); l++) {
      auto u = p[l];
      for (int j = 0; j < 4; j++)
        u[j] = ((u[j] + v[j]) % n + n) % n;
      if (S.insert(u).second)
        p.push_back(u);
    }
  }
  if ((int)S.size() != n)
    abort();
  return vector<V>(S.begin(), S.end());
}
int check(vector<V> &f, int k) {
  int n = f.size();
  auto z = grid(n, k);
  for (auto a : f)
    for (auto b : f) {
      U v = {};
      for (int i = 0; i < 8; i++)
        v[i] = z[a[0]][i] + z[b[0]][i];
      for (int j = 1; j < 4; j++)
        for (int i = 0; i < 8; i++)
          v[i] += z[(a[j] + b[4 - j]) % n][i] + z[(b[4 - j] - a[j] + n) % n][i];
      sort(v.begin(), v.end(), greater<int>());
      int s = 0;
      for (int i = 0; i < 8; i++) {
        s += v[i];
        if (s * 28 > B[i])
          return i + 1;
      }
    }
  return 0;
}
#include <cmath>
int M = 2402;
V can(V x, int n) {
  for (int &i : x)
    i = (i % n + n) % n;
  return x;
}
V add(V x, V y) {
  for (int i = 0; i < 4; i++)
    x[i] += y[i];
  return x;
}
V sub(V x, V y) {
  for (int i = 0; i < 4; i++)
    x[i] -= y[i];
  return x;
}
V times(V x, int n) {
  for (int &i : x)
    i *= n;
  return x;
}
vector<V> cube(int l, int r) {
  vector<V> g;
  for (int a = l; a <= r; a++)
    for (int b = l; b <= r; b++)
      for (int c = l; c <= r; c++)
        for (int d = l; d <= r; d++)
          g.push_back({a, b, c, d});
  return g;
}
auto X = cube(-8, 7);
ll emb(V x) {
  return 1000000ll * x[0] + 1847759ll * x[1] + 1414214ll * x[2] +
         765367ll * x[3];
}
struct Part {
  V a;
  int n, w, h;
};
vector<Part> parts() {
  set<pair<V, int>> all;
  for (auto x : cube(-2, 2))
    if (norm(x)) {
      int n = norm(x);
      for (auto z : frac(x)) {
        int g = n;
        for (int i : z)
          g = gcd(g, i);
        for (int &i : z)
          i /= g;
        all.emplace(z, n / g);
      }
    }
  cerr << "parts " << all.size() << endl;
  vector<Part> ok;
  for (auto [a, n] : all) {
    map<V, vector<int>> cls;
    int w = 100000000, mx = 0;
    for (auto x : X)
      cls[can(mul(x, a), n)].push_back(emb(x));
    for (auto &[r, f] : cls) {
      mx = max(mx, int(f.size()));
      if (int(f.size()) < M)
        continue;
      sort(f.begin(), f.end());
      for (int i = M - 1; i < int(f.size()); i++)
        w = min(w, f[i] - f[i - M + 1]);
    }
    if (mx >= M) {
      ok.push_back({a, n, w - 60, (int)cls.size()});
    }
  }
  return ok;
}
ll snorm(V p) {
  auto [a, b, c, d] = p;
  ll t = 1ll * a * a + 2ll * (c * c - b * b - d * d),
     u = 2ll * a * c - b * b - 2ll * b * d + d * d;
  return t * t - 2 * u * u;
}
V rot(V x) { return {x[0], x[3] * -1, -x[2], x[1]}; }
int failed = 0, passed = 0, huge = 0;
vector<V> group(V a, int n) {
  set<V> s;
  vector<V> p = {{}};
  s.insert(V{});
  for (int i = 0; i < 4; i++) {
    V v = {};
    v[i] = 1;
    v = can(mul(v, a), n);
    for (int l = 0; l < int(p.size()); l++) {
      V u = can(add(p[l], v), n);
      if (s.insert(u).second)
        p.push_back(u);
    }
  }
  return p;
}
bool fit(const vector<V> &f, int n) {
  if (int(f.size()) < M)
    return false;
  V l = f[0], r = f[0];
  for (auto x : f)
    for (int i = 0; i < 4; i++) {
      l[i] = min(l[i], x[i]);
      r[i] = max(r[i], x[i]);
    }
  int j = 0;
  for (int i = 1; i < 4; i++)
    if (r[i] - l[i] > r[j] - l[j])
      j = i;
  if (r[j] - l[j] <= 15 * n)
    return true;
  int t = l[j] + (r[j] - l[j] - 15 * n - 1) / 2;
  vector<V> g;
  for (auto x : f)
    if (x[j] <= t + 15 * n)
      g.push_back(x);
  if (fit(g, n))
    return true;
  g.clear();
  for (auto x : f)
    if (x[j] > t)
      g.push_back(x);
  return fit(g, n);
}
bool fitall(V p, int n) {
  map<V, vector<V>> g;
  for (auto x : X) {
    auto y = mul(x, p);
    g[can(y, n)].push_back(y);
  }
  for (auto &[k, v] : g)
    if (fit(v, n))
      return true;
  return false;
}

void solve(V p, int n) {
  if (!fitall(p, n))
    return;
  auto t = sub({n, 0, 0, 0}, p);
  ll N = snorm(t);
  if (!N)
    return;
  auto v = times(adj(t), n);
  assert(abs(N) < 1000000000);
  int g = abs(N);
  for (int u : v)
    g = gcd(g, u);
  N /= g;
  for (int &i : v)
    i /= g;
  int k = 0;
  for (int i = 0; i < 4; i++) {
    V w = {};
    w[i] = 1;
    auto y = mul(v, w);
    for (int u : y)
      k += abs(u);
  }
  k = 18 + 15 * k / abs(N);
  if (abs(N) > 2000) {
    huge++;
    cerr << "huge " << N << endl;
    return;
  }
  auto f = group(v, abs(N));
  for (auto &z : f)
    for (int &i : z) {
      assert(i * f.size() % abs(N) == 0);
      i = i * f.size() / abs(N);
    }
  if (f.size() > 3000) {
    huge++;
    cerr << "huge " << N << endl;
    return;
  }
  if (check(f, k)) {

    failed++;
    cout << "failed " << k << " " << N << " " << f.size() << " " << n;
    for (int i : p)
      cout << " " << i;
    cout << endl;
  } else
    passed++;
}

int main() {
  auto f = parts();
  map<int, int> W;
  for (auto [a, n, w, h] : f)
    if (!W[h] || w < W[h])
      W[h] = w;
  ll cnt = 0, good = 0;
  for (auto [r, n, w, h] : f) {
    assert(w > 1000000 && n <= 17 && h <= 17);
    int R = 84000000ll * n / W[h] + 1;
    assert(R <= 80);
    for (int a = r[0]; a <= R; a += n)
      for (int b = r[1] - (R + r[1]) / n * n; b <= R; b += n)
        for (int c = r[2] - (R + r[2]) / n * n; c <= R; c += n)
          for (int d = r[3] - (R + r[3]) / n * n; d <= R; d += n) {
            V p = {a, b, c, d};
            ll t = abs(snorm(p));
            if (!t || t * h > 17ll * n * n * n * n)
              continue;
            cnt++;
            bool ok = true;
            for (int i = 0; i < 4; i++) {
              if (abs(emb(p)) > 1000000ll * R)
                ok = false;
              p = rot(p);
            }
            if (!ok)
              continue;
            good++;
            solve(p, n);
            solve(times(p, -1), n);
          }
  }
  assert(!failed && !huge);
  assert(passed == 1261 && cnt == 12929 && good == 4337);
  cerr << failed << " " << passed << " " << huge << " " << cnt << " " << good
       << endl;
}
