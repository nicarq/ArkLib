#include "cohort_geometry.hpp"
#include <map>
template <typename F> void subsets(int m, F f) {
  for (int s = m;; s = (s - 1) & m) {
    f(s);
    if (!s)
      break;
  }
}
int indexOf(int x) { return __builtin_ctz(x); }
struct Profile {
  int r = 0, A = 0, M = 0;
  array<int, 9> classes{};
};
void partition(int X, int remaining, vector<int> &classes, vector<Profile> &out,
               int movers) {
  if (remaining) {
    int first = remaining & -remaining;
    subsets(remaining ^ first, [&](int S) {
      classes.push_back(S | first);
      partition(X, remaining ^ (S | first), classes, out, movers);
      classes.pop_back();
    });
    return;
  }
  int k = classes.size(), active = 0;
  bool single = false, pair = false;
  if (k < 2)
    return;
  for (int U : classes) {
    active |= U;
    single |= number(U) == 1;
    pair |= number(U) == 2 && (U & endpoints);
  }
  if (k <= 6 && single)
    return;
  if (k <= 3 && pair)
    return;
  int top = k >= 7 ? 2 : min(k, number(X));
  for (int r = 2; r <= top; r++) {
    if (r == k && pair)
      continue;
    for (int gone = 0; gone < (1 << k) - 1; gone++) {
      if (r == 2 && number(gone) > 1)
        continue;
      Profile z;
      z.r = r;
      z.A = active;
      for (int i = 0; i < k; i++) {
        if (!(gone >> i & 1))
          z.M |= classes[i];
        bits(classes[i], [&](int j) { z.classes[j] = classes[i]; });
      }
      if (movers == 2 ? number(z.M & X) == 2 && (z.M & endpoints) == endpoints
                      : number(z.M & X) >= 3)
        out.push_back(z);
    }
  }
}
vector<Profile> projective(int X, int movers) {
  vector<Profile> out;
  subsets(X, [&](int S) {
    if (number(S) != movers)
      return;
    Profile z;
    z.r = 1;
    z.M = movers == 2 ? S | endpoints : S;
    z.A = X | endpoints;
    z.classes.fill(z.A);
    out.push_back(z);
  });
  if (X == middle)
    return out;
  vector<int> classes;
  subsets(X | endpoints, [&](int rows) {
    if (number(rows & X) >= movers)
      partition(X, rows, classes, out, movers);
  });
  return out;
}
struct Plan {
  const Shape &K, &V;
  int X, N, p, q;
  using Matrix = array<int, 4>;
  Matrix prices[9][2][4][3];
  Plan(const Shape &K, const Shape &V, int X, int p, int q)
      : K(K), V(V), X(X), N(middle ^ X), p(p), q(q) {
    for (int i = 0; i < 9; i++)
      for (int v = 0; v <= 1; v++)
        for (int t = 0; t <= 3; t++)
          for (int kind = 0; kind <= 2; kind++) {
            auto &mat = prices[i][v][t][kind];
            mat.fill(impossible);
            int upper = kind == 0 ? 256 : kind == 1 ? p : 15;
            for (const auto &z : (v ? V : K).rows[i].choices) {
              if (z.width > upper || z.fee > q - t)
                continue;
              if ((i == 0 || i == 8) && z.late > p + number(X))
                continue;
              mat[z.edge] = max(mat[z.edge], z.added);
            }
          }
  }
  int unused(int held, int related, int off, int quiet, int r, int capped,
             int fixed, bool span) const {
    int l = 0, h = impossible;
    for (int i = 0; i < 9; i++) {
      int f = 1 << i;
      if (held & f) {
        h = impossible;
        continue;
      }
      int sub = off & f                ? r
                : related & f          ? r - 1
                : !span && (quiet & f) ? 1
                                       : 0;
      bool v = span || ((off | related) & f);
      int kind = capped & f ? 2 : (N | fixed) & f ? 1 : 0;
      const auto &w = prices[i][v][min(3, sub)][kind];
      int ll = max(l + w[0], h + w[1]), hh = max(l + w[2], h + w[3]);
      l = ll;
      h = hh;
    }
    return l;
  }
  bool ordinary(const Profile &s, int local = 0, bool fixed = false) const {
    if (s.r > q)
      return false;
    if (s.r >= 2 && fixed && (s.A & endpoints))
      return false;
    if (s.r >= 2 && local &&
        s.classes[indexOf(local)] != s.classes[indexOf(local & (local - 1))])
      return false;
    int inactive = whole ^ s.A, quiet = s.A ^ s.M;
    return allPairs(s.M, [&](int i, int j, int pair) {
      int related = s.classes[i] | s.classes[j];
      bool same = s.classes[i] == s.classes[j];
      int upper = K.pairs[i][j].bound[q];
      if (same)
        upper = min(upper, V.pairs[i][j].bound[q - s.r + 1]);
      if (pair == local)
        upper = min(upper, 5);
      if (upper + unused(pair, related, inactive, quiet, s.r, local,
                         fixed ? endpoints : 0, !same && s.r == 2) <
          p)
        return false;
      if ((s.r == 3 || (s.r == 2 && number(s.M & X) == 2)) &&
          number(quiet) == 2) {
        int u = indexOf(quiet), v = indexOf(quiet & (quiet - 1));
        if (s.classes[u] == s.classes[v] &&
            upper + V.pairs[u][v].bound[q - s.r + 1] +
                    unused(pair | quiet, related, inactive, 0, s.r, local,
                           fixed ? endpoints : 0, false) <
                p)
          return false;
      }
      return true;
    });
  }
  bool repeated(int D, int T, int local = 0, bool fixed = false) const {
    if (q < 1)
      return false;
    return allPairs(T, [&](int i, int j, int pair) {
      int upper = K.pairs[i][j].bound[q];
      return upper + unused(pair, 0, N, D, 1, D | local, fixed ? endpoints : 0,
                            false) >=
             p;
    });
  }
};
struct Counts {
  uint64_t tried = 0, basic = 0, remaining = 0;
};
template <typename F> bool hasLocal(int eligible, F f) {
  if (f(endpoints))
    return true;
  for (int s = eligible; s; s &= s - 1)
    if (f((s & -s) | 1) || f((s & -s) | 256))
      return true;
  return false;
}
void run(int movers) {
  map<array<int, 3>, Counts> totals;
  for (int X = 2; X <= middle; X += 2) {
    int x = number(X);
    if (x < (movers == 2 ? 2 : 4))
      continue;
    auto choices = projective(X, movers);
    for (int b = 23; b <= 28; b++)
      for (int band = 0; band <= 3; band++) {
        Shape K(b, band, whole, true), V(b, band, X | endpoints, true);
        for (int c = 1; c <= 2; c++)
          for (int p = 7 * x + 4 * c + 1; p <= 211; p++) {
            int q = p - 7 * x - 4 * c;
            Plan normal(K, V, X, p, q), less(K, V, X, p, q - 1);
            for (const auto &s : choices) {
              auto &z = totals[{0, x, c}];
              z.tried++;
              if (!normal.ordinary(s))
                continue;
              z.basic++;
              if (movers == 2)
                assert(x >= 4 && (x != 4 || s.r > 1));
              bool left =
                  c == 2 || (movers == 3 && less.ordinary(s, 0, true)) ||
                  hasLocal(X, [&](int m) { return normal.ordinary(s, m); });
              assert(!left);
            }
          }
        if (x < 5)
          continue;
        for (int d = 2; d <= x - 3; d++)
          for (int classes = 1; classes <= d / 2; classes++) {
            int basis = x - d + classes;
            for (int c = 1; c <= 2; c++)
              for (int p = 7 * basis + 4 * c + 1; p <= 211; p++) {
                int q = p - 7 * basis - 4 * c;
                Plan normal(K, K, X, p, q), less(K, K, X, p, q - 1);
                subsets(X, [&](int D) {
                  if (number(D) != d)
                    return;
                  int C = X ^ D;
                  subsets(C, [&](int T) {
                    if (number(T) != movers)
                      return;
                    if (movers == 2)
                      T |= endpoints;
                    auto &z = totals[{1, x, c}];
                    z.tried++;
                    if (!normal.repeated(D, T))
                      return;
                    z.basic++;
                    bool local = hasLocal(
                        C, [&](int m) { return normal.repeated(D, T, m); });
                    if (movers == 2) {
                      if (c == 1 && !local)
                        return;
                      assert(c == 2 && b == 28 && band == 0 && X == 218 &&
                             D == 80 && T == 393 && p == 41 && q == 5);
                      int row4 = 256 * (8 * b - 124 + 4) - 16768;
                      assert(row4 % 11 == 0 && (row4 + 256) % 11 == 3);
                      z.remaining++;
                      cout << "tail " << movers << " " << b << " " << band
                           << " " << X << " " << D << " " << T << " " << p
                           << "\n";
                      return;
                    }
                    assert(c == 1 && !local);
                    if (!less.repeated(D, T, 0, true))
                      return;
                    z.remaining++;
                    cout << "tail " << movers << " " << b << " " << band << " "
                         << X << " " << D << " " << T << " " << p << "\n";
                    assert(b == 28 && band == 0 && x == 5 && d == 2 &&
                           basis == 4 && p == 34 && q - 1 == 1);
                    int shortCuts = 0;
                    bits(D, [&](int i) {
                      shortCuts += ((8 * b - 124 + i) * 256 - 16768) % 11 >= 9;
                    });
                    assert(shortCuts < 2);
                  });
                });
              }
          }
      }
  }
  for (auto [k, z] : totals)
    cout << "count " << movers << " " << k[0] << " " << k[1] << " " << k[2]
         << " " << z.tried << " " << z.basic << " " << z.remaining << "\n";
}

int main() {
  run(2);
  run(3);
}
