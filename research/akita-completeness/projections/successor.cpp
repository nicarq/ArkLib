#include "shapes.hpp"

struct Report {
  int profiles = 0, bases = 0, masks = 0, unions = 0, geometries = 0,
      active = 0, paired = 0, common = 0, many = 0, three = 0;
};
bool possible(const Probe &q) {
  for (int r : {q.a, q.g}) {
    bool supported = false;
    for (int B : q.G.bases[r]) {
      if (!q.anchor(B))
        continue;
      for (int T : q.G.bases[q.m])
        if ((T & B) == B && q.stage(B, T, true)) {
          supported = true;
          break;
        }
      if (supported)
        break;
    }
    if (!supported)
      return false;
  }
  return true;
}
void finish(Probe &q, Report &report) {
  ++report.active;
  auto &t = q.t;
  assert(q.g == q.a && t.u == 0 && q.G.block >= 24);
  int common = q.high;
  for (int B : q.allB)
    if (q.live[B])
      common &= B;
  for (int i = 0; i < 9; i++)
    for (int j = i + 1; j < 9; j++) {
      int mask = bit(i) | bit(j);
      if ((mask & q.low) || mask == E)
        continue;
      Probe paired(t, q.g, q.low);
      paired.base.cap(mask, q.strip);
      ++report.paired;
      assert(!paired.init());
    }
  if (!t.c) {
    if (common)
      ++report.common;
    else {
      assert(q.a >= 3 && countset(q.low) <= 1 && countset(q.high) > q.m);
      ++report.many;
    }
  } else {
    assert(t.c == 1 && t.p - t.o + t.a == 8 * q.m + 4 && countset(common) >= 3);
    Costs both(t.H);
    both.cap(E, q.strip);
    assert(!q.ordinary(both));
    ++report.three;
    cout << "three common coloops block " << q.G.block << " band " << q.G.band
         << " exterior " << t.o << " p " << t.p << " rows";
    eachbit(common, [&](int i) { cout << ' ' << i; });
    cout << '\n';
  }
}
void scan_rank(int a) {
  int m = a + 1;
  Report total;
  for (int b = 23; b <= 28; b++)
    for (int band = 0; band < 4; band++) {
      Graph G(511, b, band);
      for (int o = 0; o <= min(192, (9 * 64 + 17 - 11 * (8 * m - a)) / 2);
           o++) {
        G.prepare(o);
        int top = G.top();
        vector<array<int, 4>> batch;
        for (int p = 8 * m - a + o; p <= top; p++)
          for (int mode = 0; mode < 4; mode++) {
            Test t(G, a, m, mode, p);
            if (!t.valid() || !t.fits())
              continue;
            ++total.profiles;
            for (int g = max(0, a + t.lo - p); g <= a; g++) {
              Probe raw(t, g, 0);
              if (!possible(raw))
                continue;
              ++total.bases;
              eachsub(I, [&](int low) {
                if (!t.fits(low))
                  return;
                ++total.masks;
                Probe q(t, g, low);
                if (!q.init())
                  return;
                ++total.unions;
                batch.push_back({p, mode, g, low});
              });
            }
          }
        if (batch.empty())
          continue;
        auto pass = [&](Graph &H) {
          ++total.geometries;
          int top = H.top();
          for (auto r : batch) {
            auto [p, mode, g, low] = r;
            if (p > top)
              continue;
            Test t(H, a, m, mode, p);
            Probe q(t, g, low);
            if (q.init())
              finish(q, total);
          }
        };
        if (o < 11 && b >= 24) {
          Shapes choices(G);
          for (auto &s : choices.choices) {
            Graph H = G;
            choices.create(s, H);
            pass(H);
          }
        } else
          pass(G);
      }
    }
  assert(total.active == total.common + total.many + total.three);
  cout << "rank " << a << " projected " << m << " profiles " << total.profiles
       << " initial bases " << total.bases << " ordinary masks " << total.masks
       << " after iteration " << total.unions << " layouts " << total.geometries
       << " final records " << total.active << " pair tests " << total.paired
       << " common " << total.common << " many " << total.many << " three "
       << total.three << "\n";
}
#ifdef NDEBUG
#error Run the arithmetic with assertions enabled
#endif
int main() {
  scan_rank(3);
  scan_rank(4);
}
