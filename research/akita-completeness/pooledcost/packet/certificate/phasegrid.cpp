#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>
using namespace std;
using I = int64_t;
using L = __int128;
using Q = pair<I, I>;
constexpr I P = 1000000, R = 100000000000000, D = 100000000, BLOCKS = 30;
struct Upper {
  I alpha, a, w[7], charge;
};
struct Lower {
  I b, alpha, beta;
};
struct Rate {
  I direct;
  vector<Upper> H;
  vector<Lower> L;
};
struct Feature {
  I k, g, z;
};
array<Rate, 129> rates;
I reversal[129], powers[4][256][2];
I ceilq(L a, I b) {
  assert(a >= 0 && b > 0);
  return (a + b - 1) / b;
}
I floord(L a, I b) { return a >= 0 ? a / b : -ceilq(-a, b); }
I ceil_sqrt(I a) {
  assert(a >= 0);
  I b = sqrt((double)a);
  while (b * b < a)
    b++;
  while (b > 0 && (b - 1) * (b - 1) >= a)
    b--;
  assert(b * b >= a && (!b || (b - 1) * (b - 1) < a));
  return b;
}
I expn(I a, bool up) {
  assert(a >= 0);
  if (a > 40 * D)
    return up ? 1 : 0;
  I x = powers[0][a & 255][up];
  for (int j = 1; j < 4 && a >> 8; j++) {
    a >>= 8;
    L y = (L)x * powers[j][a & 255][up];
    x = (y + (up ? R - 1 : 0)) / R;
  }
  return x;
}
I charge(const I *v) {
  I ans = 0;
  for (int j = 0; j < 4; j++) {
    I z = 0;
    for (int i = 0; i < 7; i++)
      z += (2 - ((i + j) % 4 == 0)) * v[i];
    ans = max(ans, z);
  }
  return ans;
}
I rho(I g, I z, I r, I s) {
  I a = g * r + 1000 * z, b = g * s + 1000 * z;
  if (a <= 0 && b >= 0)
    return P;
  I t = a > 0 ? r : s, v = g * 1000 + 2 * z * t;
  if (v <= 0)
    return P;
  I q = abs(g * t + 1000 * z);
  I w = min(I(707107), q * P / v);
  I u = max(I(0), P * P - 2 * w * w);
  return ceilq(P + ceil_sqrt(u), 2);
}
Q calc(Feature f, I u, I h, I r, I s) {
  auto [k, g, z] = f;
  I lo = max(I(0), u * (g * 1000 + 2 * min(z * r, z * s)) / 1000);
  I hi = ceilq(h * (g * 1000 + 2 * max(z * r, z * s)), 1000);
  I e = min(hi, 14336 * g + 16384 * abs(z));
  I t = min(k, ceil_sqrt(ceilq(e, 126)));
  I delta = BLOCKS * reversal[t];
  I top = R, bot = -R;
  const Rate &p = rates[k];
  if (lo) {
    I span =
        min(rho(g, z, r, s), max(P / 16, ceilq(7 * BLOCKS * k * k * P, lo)));
    assert(P / 16 <= span && span <= P);
    for (auto &H : p.H) {
      I a = H.a, base = expn(lo * a, true), diff[7];
      if (base + delta >= top)
        continue;
      for (int i = 0; i < 7; i++) {
        I power = lo * (a * P - (a - H.w[i]) * span) / P;
        diff[i] = expn(power, true) - base;
      }
      I b = base + ceilq((L)P * charge(diff), 224 * span);
      I left = lo * span, drop = 0;
      for (int i = 6; i >= 0; i--) {
        I used = min(left, BLOCKS * k * k * P);
        drop += (a - H.w[i]) * used;
        left -= used;
      }
      I mx = ceilq(drop, lo);
      if (mx) {
        I edge = expn(lo * (a * P - mx) / P, true);
        I v = base +
              ceilq((L)max(I(0), edge - base) * min(H.charge * P, 224 * mx),
                    224 * mx);
        b = min(b, v);
      }
      top = min(top, ceilq((L)(P - H.alpha) * b + (L)H.alpha * R, P) + delta);
    }
  }
  bot = max(-top, k <= 64 ? I(0) : -R);
  if (p.direct)
    bot = max(bot, expn(hi * p.direct, false));
  for (auto &l : p.L) {
    I y = expn(hi * l.b, false);
    bot = max(
        bot, floord((L)(P + l.alpha) * y - (L)l.alpha * R - (L)l.beta * hi, P) -
                 delta);
  }
  assert(-R <= bot && bot <= top && top <= R);
  return {top, bot};
}
int main() {
#ifdef NDEBUG
  return 1;
#endif
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  int K, F, N;
  cin >> K >> F >> N;
  cout << K << " " << N << "\n";
  for (int j = 0; j < 4 * K; j++) {
    I q;
    cin >> q;
    cout << q << " ";
  }
  cout << "\n";
  for (int j = 0; j < 256; j++) {
    I q;
    cin >> q;
    cout << q << " ";
  }
  cout << "\n";
  vector<Feature> features(F);
  for (auto &f : features)
    cin >> f.k >> f.g >> f.z;
  vector<vector<pair<int, I>>> ids(K);
  for (auto &v : ids) {
    int n;
    cin >> n;
    v.resize(n);
    int m = 0;
    for (auto &[a, w] : v) {
      cin >> a >> w;
      m += w;
    }
    assert(m == 384);
  }
  int caps, A, B;
  cin >> caps >> A >> B;
  for (int i = 0; i < caps; i++) {
    int k;
    cin >> k;
    auto &p = rates[k];
    cin >> p.direct;
    p.H.resize(A);
    p.L.resize(B);
    for (auto &e : p.H) {
      cin >> e.alpha >> e.a;
      I v[7];
      for (int j = 0; j < 7; j++) {
        cin >> e.w[j];
        v[j] = e.a - e.w[j];
      }
      assert(is_sorted(v, v + 7) && v[0] >= 0);
      e.charge = charge(v);
    }
    for (auto &e : p.L)
      cin >> e.b >> e.alpha >> e.beta;
  }
  for (auto &x : reversal)
    cin >> x;
  for (auto &a : powers)
    for (auto &b : a)
      cin >> b[0] >> b[1];
  vector<Q> vals(F);
  for (int i = 0; i < N; i++) {
    I u, h, r, s;
    cin >> u >> h >> r >> s;
    cout << u << " " << h << " " << r << " " << s;
    for (int j = 0; j < 32; j++) {
      I v;
      cin >> v;
      cout << " " << v;
    }
    assert(cin);
    for (int j = 0; j < F; j++)
      vals[j] = calc(features[j], u, h, r, s);
    for (auto &v : ids) {
      I a = 0, b = 0;
      for (auto [j, w] : v) {
        a += w * vals[j].first;
        b += w * vals[j].second;
      }
      cout << " " << ceilq((L)a * P, 384 * R) << " "
           << floord((L)b * P, 384 * R);
    }
    cout << "\n";
  }
}
