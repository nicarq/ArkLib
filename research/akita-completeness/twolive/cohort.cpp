#include "cohort_geometry.hpp"
#include <string_view>
struct State {
  const Shape &K, &V;
  int p, q, X, F, r;
  enum Cost { Old, Known, Free, KnownDup, FreeDup };
  array<int, 4> price[9][5];
  State(const Shape &K, const Shape &V, int p, int q, int X, int r)
      : K(K), V(V), p(p), q(q), X(X), F(middle ^ X), r(r) {
    for (int i = 0; i < 9; i++)
      for (int kind = 0; kind < 5; kind++) {
        bool next = kind == Known || kind == KnownDup;
        bool lower = next || kind == Old;
        bool duplicate = kind >= KnownDup;
        int exterior = kind == Old ? q - r : next ? q - r + 1 : q;
        int cap = duplicate ? 15 : kind == Old ? p : 256;
        auto &f = price[i][kind];
        f.fill(impossible);
        for (const auto &z : (lower ? V : K).rows[i].choices) {
          if (z.fee > exterior || z.width > cap)
            continue;
          if ((i == 0 || i == 8) && z.late > p + 3)
            continue;
          f[z.edge] = max(f[z.edge], z.added);
        }
      }
  }
  int outside(int pair, int related, int duplicate) const {
    int l = 0, h = impossible;
    for (int i = 0; i < 9; i++) {
      int b = 1 << i;
      if (pair & b) {
        h = impossible;
        continue;
      }
      auto kind = F & b         ? Old
                  : related & b ? (duplicate & b ? KnownDup : Known)
                                : (duplicate & b ? FreeDup : Free);
      auto z = price[i][kind];
      int ll = max(l + z[0], h + z[1]), hh = max(l + z[2], h + z[3]);
      l = ll;
      h = hh;
    }
    return l;
  }
  bool rankOne() const {
    return allPairs(X, [&](int i, int j, int pair) {
      return V.pairs[i][j].bound[q] + outside(pair, whole, 0) >= p;
    });
  }
  bool rankTwo(int A, int D) const {
    int B = (X ^ A) | endpoints;
    return allPairs(X | endpoints, [&](int i, int j, int pair) {
      bool same = !(A & pair) || !(B & pair);
      int rank = K.pairs[i][j].bound[q];
      if (same)
        rank = min(rank, V.pairs[i][j].bound[q - 1]);
      if (D == pair)
        rank = min(rank, 5);
      int related = same ? (pair & A ? A : B) : whole;
      return rank + outside(pair, related, D) >= p;
    });
  }
};
int main(int argc, char **argv) {
  assert(argc == 1 || (argc == 2 && string_view(argv[1]) == "plain"));
  bool weighted = argc == 1;
  array<uint64_t, 4> tried{}, survived{};
  for (int b = 23; b <= 28; b++)
    for (int band = 0; band < 4; band++) {
      Shape K(b, band, whole, weighted);
      for (int X = 2; X <= middle; X += 2)
        if (number(X) == 3) {
          Shape V(b, band, X | endpoints, weighted);
          for (int c = 1; c <= 2; c++)
            for (int p = 21 + 4 * c + 1; p <= 211; p++) {
              int q = p - 21 - 4 * c;
              int base = 2 * (c - 1);
              State one(K, V, p, q, X, 1);
              tried[base]++;
              if (one.rankOne())
                survived[base]++;
              if (q == 1)
                continue;
              State two(K, V, p, q, X, 2);
              bits(X, [&](int i) {
                int A = X ^ (1 << i);
                tried[base + 1]++;
                if (!two.rankTwo(A, 0))
                  return;
                if (c == 1 && !two.rankTwo(A, endpoints) &&
                    !two.rankTwo(A, (1 << i) | 1) &&
                    !two.rankTwo(A, (1 << i) | 256))
                  return;
                cout << "tail " << b << " " << band << " " << X << " " << c
                     << " " << p << " " << i << "\n";
                survived[base + 1]++;
              });
            }
        }
    }
  for (int k = 0; k < 4; k++) {
    cout << "count " << k / 2 + 1 << " " << k % 2 + 1 << " " << tried[k] << " "
         << survived[k] << "\n";
    if (weighted)
      assert(!survived[k]);
  }
}
