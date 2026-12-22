#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using I = __int128;
using Poly = array<I, 24>;
using Tap = array<int, 8>;
struct Edge {
  int src, dst, weight, phase, square;
};
string decimal(I x) {
  if (x < 0)
    return "-" + decimal(-x);
  if (!x)
    return "0";
  string s;
  for (; x; x /= 10)
    s += '0' + x % 10;
  reverse(s.begin(), s.end());
  return s;
}
int main(int argc, char **argv) {
#ifdef NDEBUG
  return 1;
#endif
  ios::sync_with_stdio(false);
  assert(argc == 1 || (argc == 2 && string(argv[1]) == "--windows"));
  int W, A;
  cin >> W >> A;
  assert(W > 0 && W < 2000 && A > 0 && A < 100);
  vector<int> masks(A);
  for (auto &m : masks) {
    cin >> m;
    assert(0 <= m && m < (1 << 23));
  }
  for (int index = 0; index < W; index++) {
    int lanes;
    cin >> lanes;
    assert(lanes >= 0 && lanes <= 4);
    int width = 0, first = 8, final = -1;
    vector<Tap> taps(lanes);
    vector<int> last(lanes), delta(lanes);
    for (int l = 0; l < lanes; l++) {
      int lo = 8, hi = -1;
      for (int i = 0; i < 8; i++) {
        int x;
        cin >> x;
        assert(-1 <= x && x <= 2);
        taps[l][i] = x;
        if (x) {
          lo = min(lo, i);
          hi = i;
        }
      }
      first = min(first, lo);
      final = max(final, hi);
      assert(lo <= hi);
      last[l] = hi;
      delta[l] = hi - lo;
      width += delta[l];
    }
    assert(width <= 8 && cin);
    int states = 1 << width;
    vector<vector<Edge>> steps;
    int free = 0;
    vector<int> live{0};
    for (int g = -7; g <= 15; g++) {
      int active = 0;
      for (int l = 0; l < lanes; l++)
        if (g + last[l] >= 0 && g + last[l] < 16)
          active |= 1 << l;
      free += __builtin_popcount(active);
      vector<bool> present(states);
      vector<Edge> edges;
      for (int u : live) {
        map<int, array<int, 3>> agg;
        for (int branch = active;; branch = (branch - 1) & active) {
          int v = 0, phase = 0, k = 0;
          for (int l = 0; l < lanes; l++) {
            int d = delta[l], mask = (1 << d) - 1;
            int word = ((u >> k) & mask) | (((branch >> l) & 1) << d);
            for (int j = 0; j <= d; j++)
              if ((word >> j) & 1)
                phase += taps[l][last[l] - d + j];
            v |= (word >> 1) << k;
            k += d;
          }
          auto &p = agg[v];
          ++p[0];
          int c = phase % 2 ? 0 : (phase % 4 ? -1 : 1);
          p[1] += c;
          p[2] += c * c;
          if (!branch)
            break;
        }
        for (auto [v, p] : agg) {
          present[v] = true;
          edges.push_back({u, v, p[0], p[1], p[2]});
        }
      }
      live.clear();
      for (int v = 0; v < states; v++)
        if (present[v])
          live.push_back(v);
      steps.push_back(std::move(edges));
    }
    assert(free == lanes * 16 && steps.size() == 23);
    if (argc > 1) {
      if (!lanes)
        continue;
      vector<I> a(states), b(states);
      for (int t : {first, final}) {
        cout << index << " " << t;
        for (int s = 0; s < 128; s += 8) {
          fill(a.begin(), a.end(), 0);
          constexpr I scale = 1000000000000000;
          a[0] = scale;
          for (int g = -7; g <= 15; g++) {
            fill(b.begin(), b.end(), 0);
            int hit = s - g;
            hit = (hit + 128) % 128;
            int r = hit < 121    ? 509
                    : hit < 123  ? 535
                    : hit < 126  ? 620
                    : hit == 126 ? 800
                                 : 1000;
            if (g < -t || g >= 16 - t)
              r = 1000;
            int u = 1000 + r, v = 1000 - r;
            int den = 4000000;
            for (int h : last)
              if (0 <= g + h && g + h < 16)
                den *= 2;
            for (auto [i, j, m, c, p] : steps[g + 7]) {
              int y = m * u * u + 2 * u * v * c + v * v * p;
              assert(0 <= y && y <= den);
              b[j] += a[i] * y;
            }
            for (auto &x : b)
              x = (x + den - 1) / den;
            a.swap(b);
          }
          I result = accumulate(a.begin(), a.end(), (I)0);
          assert(result >= 0 && result <= scale + 23 * states);
          cout << " " << decimal(min(result, scale));
        }
        cout << "\n";
      }
      continue;
    }
    vector<Poly> a(states), b(states);
    for (int mask : masks) {
      fill(a.begin(), a.end(), Poly{});
      a[0][0] = 1;
      int degree = 0;
      for (int i = 0; i < 23; i++) {
        bool hit = mask >> i & 1;
        fill(b.begin(), b.end(), Poly{});
        for (auto [u, v, r, c, square] : steps[i]) {
          if (!hit)
            c = 0;
          for (int j = 0; j <= degree; j++)
            b[v][j] += r * a[u][j];
          if (c)
            for (int j = 0; j <= degree; j++)
              b[v][j + 1] += c * a[u][j];
        }
        a.swap(b);
        degree += hit;
      }
      Poly q{};
      for (auto &row : a)
        for (int j = 0; j <= degree; j++)
          q[j] += row[j];
      assert(q[0] == ((I)1 << free));
      cout << index << " " << mask;
      for (int j = 0; j <= degree; j++)
        cout << " " << decimal(q[j]);
      cout << "\n";
    }
  }
  int v;
  cin >> v;
  assert(cin.eof());
}
