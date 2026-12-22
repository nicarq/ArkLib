#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
using I = int64_t;
using L = __int128;
struct Range {
  int u, h, r, s;
  vector<I> lim;
  array<I, 32> out;
};
I ceilq(L a, I b) { return a >= 0 ? (a + b - 1) / b : -((-a) / b); }
int main(int argc, char **argv) {
#ifdef NDEBUG
  return 1;
#endif
  assert(argc >= 4 && argc % 2 == 0);
  ifstream in(argv[1]);
  int K, N;
  in >> K >> N;
  for (int i = 0; i < 4 * K + 256; i++) {
    I x;
    in >> x;
  }
  vector<Range> bins(N);
  for (auto &q : bins) {
    in >> q.u >> q.h >> q.r >> q.s;
    q.lim.resize(32 + 2 * K);
    for (I &x : q.lim) {
      in >> x;
      assert(abs(x) <= 128000000);
    }
    for (int j = 0; j < 32; j++)
      q.out[j] = q.lim[j] * 224;
  }
  assert(in);
  map<int, vector<I>> extra;
  for (int file = 2; file < argc; file += 2) {
    ifstream w(argv[file]), a(argv[file + 1]);
    int t, U, V, r, s;
    while (w >> t >> U >> V >> r >> s) {
      int tt, x, y, z, d, j;
      I b, e, m;
      a >> tt >> x >> y >> z >> d >> b >> e >> m >> j;
      assert(t == tt && U == x && V == y && r == z && s == d && j >= 0 &&
             j < N);
      I total = 0;
      vector<I> *row = nullptr;
      if (t < 128) {
        assert(0 <= t && t % 4 == 0);
        total = 1;
      } else {
        int a = t % 100, b = t / 100 % 100, c = t / 10000;
        assert(1 <= a && a <= b && b < 32 && c <= 2);
        for (int i = a; i <= b; i++)
          total += c == 0 ? 1 : c == 1 ? i - a + 2 : (i - a + 2) * (i - a + 2);
        row = &extra[t];
        if (row->empty())
          row->assign(N, INT64_MAX);
      }
      a >> x >> y >> z >> d;
      vector<pair<int, I>> v;
      for (int i = 0; i < 32 + K; i++) {
        I coeff;
        w >> coeff;
        if (coeff)
          v.emplace_back(i < 32 ? i : 32 + 2 * (i - 32) + (coeff < 0), coeff);
      }
      assert(w && a);
      I peak = INT64_MIN;
      for (int l = 0; l < N; l++) {
        auto &p = bins[l];
        I fee = 0;
        for (auto [i, c] : v)
          fee += c * p.lim[i];
        if (l == j)
          assert(fee == m);
        if (p.u < V && p.h > U && p.r < s && p.s > r)
          peak = max(peak, fee);
        I h = ceilq(224 * total * ((L)b + e + 240 * (L)fee), 240000000);
        assert(h >= 0);
        if (row)
          (*row)[l] = min((*row)[l], h);
        else
          p.out[t / 4] = min(p.out[t / 4], h);
      }
      assert(m == peak);
    }
    assert(w.eof());
    a >> t;
    assert(a.eof());
  }
  ofstream joined("multipack.txt");
  for (auto &[id, column] : extra)
    joined << id << " ";
  joined << "\n";
  for (int j = 0; j < N; j++) {
    auto &p = bins[j];
    joined << p.u << " " << p.h << " " << p.r << " " << p.s;
    for (auto &[id, column] : extra)
      joined << " " << column[j];
    joined << "\n";
  }
  assert(joined);
  for (auto &p : bins) {
    cout << p.u << " " << p.h << " " << p.r << " " << p.s;
    for (auto v : p.out)
      cout << " " << v;
    cout << "\n";
  }
}
