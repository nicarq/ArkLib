#include "../cohort_geometry.hpp"

#ifdef NDEBUG
#error Run with assertions enabled
#endif
using Table = array<int, 4>;
using Caps = array<int, 9>;
int id(int set) { return __builtin_ctz(set); }
int m2(int i, int j) { return (1 << i) | (1 << j); }
struct Site {
  const Shape &K;
  int omission[9][4]{};

  Site(const Shape &K) : K(K) {
    for (int i = 0; i < 9; i++) {
      auto &r = K.rows[i];
      for (int k = 0; k < 4; k++)
        for (int a = 0; a < 3; a++)
          if (!(k >> a & 1) && r.cut[a].len)
            omission[i][k] += 11 - r.cut[a].len;
    }
  }
};
struct Budget {
  const Site &site;
  int p, q;
  Table mats[9][2][4][257];
  Budget(const Site &s, int p, int q) : site(s), p(p), q(q) {
    assert(q >= 1);
    for (int i = 0; i < 9; i++)
      for (int loss = 0; loss <= 1; loss++)
        for (int key = 0; key < 4; key++) {
          auto &m = mats[i][loss][key];
          for (auto &v : m)
            v.fill(impossible);
          auto &r = site.K.rows[i];
          for (auto z : r.choices) {
            if (z.fee > q - loss)
              continue;
            int w = z.width;
            for (int t = 0; t < 2; t++)
              if (key & z.edge & (1 << t))
                w -= r.cut[t].len;
            m[w][z.edge] = max(m[w][z.edge], z.added);
          }
          for (int w = 1; w <= 256; w++)
            for (int t = 0; t <= 3; t++)
              m[w][t] = max(m[w][t], m[w - 1][t]);
        }
  }
  int upper(int held, const Caps &caps, const Caps &level,
            int quiet = 0) const {
    int l = 0, h = impossible;
    for (int i = 0; i < 9; i++) {
      if (held >> i & 1) {
        h = impossible;
        continue;
      }
      int key = (i && level[i] > level[i - 1]) |
                ((i < 8 && level[i] > level[i + 1]) << 1);
      auto &v = mats[i][quiet >> i & 1][key][caps[i]];
      int ll = max(l + v[0], h + v[1]), hh = max(l + v[2], h + v[3]);
      l = ll;
      h = hh;
    }
    return l;
  }
  int rank(int S) const {
    assert(number(S) == 2);
    return site.K.pairs[id(S)][id(S & (S - 1))].bound[q];
  }
  int b(int T, int i) const {
    return site.omission[i][(i && ((T >> (i - 1)) & 1)) |
                            ((i < 8 && (T >> (i + 1) & 1)) << 1)];
  }
};
