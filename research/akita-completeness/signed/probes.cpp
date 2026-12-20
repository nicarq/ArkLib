#include "law/prefix.hpp"
int main() {
  int altered = 0;
  for (Z z : {ii, q - ii}) {
    set<Z> seen;
    for (int x = -8; x < 8; x++)
      for (int y = -8; y < 8; y++)
        seen.insert(mod(x + Wide(z) * y));
    assert(seen.size() == 256);
    Field::root = z;
    for (int i = 0; i < 128; i++) {
      P v(128);
      v[i] = 1;
      auto p = Field::project(pack(v), 0);
      for (int c = 0; c < 64; c++) {
        int h = c / 16, t = 4 * (c % 16) + h;
        Z result = h ? mod(p[c] + Wide(z) * p[16 * (4 - h) + c % 16]) : p[c];
        assert(result == mod((h ? 2 : 1) * (v[t] + Wide(z) * v[t + 64])));
        if (h && result != mod(p[c] + Wide(z) * p[16 * h + c % 16]))
          ++altered;
      }
    }
  }
  assert(altered > 0);
  Prefix p;
  for (int j = 0; j < 110 * 2048; j++)
    p.T[j] = center(Wide(987654321) * j + 123456789);
  digits(p.td, 0, p.T, 16, 8, 256);
  P orig = p.td;
  int base = (29 * 1024 - 15808) * 128;
  assert(base + 12 * 2048 == (int)orig.size());
  for (int i = 0; i < 3072; i++) {
    Wide a = 0;
    for (int j = 7; j >= 0; j--)
      a = 16 * a + orig[base + i / 256 * 2048 + j * 256 + i % 256];
    assert(center(a) == p.T[108 * 2048 + 1024 + i]);
    assert(center(a) != p.T[108 * 2048 + 1023 + i]);
    p.T[108 * 2048 + 1024 + i] = center(a + 1);
  }
  digits(p.td, 0, p.T, 16, 8, 256);
  for (int s = 0; s < 4; s++) {
    vector<int> change;
    for (int j = 0; j < 8 * (cuts[s + 1] - cuts[s]); j++) {
      int pos = cuts[s] * 8 + j;
      if (slice(orig, pos, 2048) != slice(p.td, pos, 2048))
        change.push_back(j);
    }
    if (s != 3)
      assert(change.empty());
    else
      assert(change.size() == 12 && change.front() == 212 &&
             change.back() == 223);
  }
  for (int j : {130, 191, 211, 212, 223}) {
    fill(p.setup.begin(), p.setup.end(), 0);
    p.setup[2048 * j] = 1;
    for (int s = 0; s < 4; s++) {
      auto y = p.B(s);
      P expected(512);
      if (j < 8 * (cuts[s + 1] - cuts[s]))
        copy_n(p.td.begin() + 2048 * (cuts[s] * 8 + j), 256, expected.begin());
      assert(y == expected);
    }
  }
  cout << "Both packed projections passed all basis tests. Recovered all 3072 "
          "native words. Changed B1 entries 212 through 223 in slice 3 only. "
          "B1 edge probes passed."
       << endl;
}
