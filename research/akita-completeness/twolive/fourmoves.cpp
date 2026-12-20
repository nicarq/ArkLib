#include "fourmoves.hpp"
#include <bitset>
#include <set>

template <class F> bool every(int s, F fn) {
  for (; s; s &= s - 1)
    if (!fn(s & -s))
      return false;
  return true;
}
template <class F> bool some(int s, F fn) {
  return !every(s, [&](int d) { return !fn(d); });
}
int unit(int s) { return n(s) == 1 ? s : 0; }
struct Candidate {
  Model &z;
  int i, X, k, N;
  Candidate(Model &z, int i, int X) : z(z), i(i), X(X), k(bit(i)), N(I ^ X) {}
  template <class F> bool screened(F attempt, bool all = false) const {
    z.geom = z.station = nullptr;
    if (!attempt(false))
      return false;
    bool success = false;
    auto withStationary = [&]() {
      z.station = nullptr;
      if (z.qx > 11) {
        success |= attempt(true);
        return;
      }
      for (const auto &shape : possibleShapes(z.s, z.qx - 1, unanchored, N)) {
        z.station = &shape;
        success |= attempt(true);
        if (success && !all)
          return;
      }
    };
    if (z.qy > 10)
      withStationary();
    else
      for (const auto &shape : possibleShapes(z.s, z.qy, i)) {
        z.geom = &shape;
        z.station = nullptr;
        if (attempt(false))
          withStationary();
        if (success && !all)
          break;
      }
    z.geom = z.station = nullptr;
    return success;
  }
  bool basis(int T, bool y, int strips = 0) const {
    int rank = y ? z.g : z.f;
    for (int A = T; A; A = (A - 1) & T)
      if (n(A) == rank && (y ? (A & k) : (A & X))) {
        if (z.test(i, A | k, T, rank, N, 0, 0, strips))
          return true;
      }
    return false;
  }
  bool initial(int T) const {
    return screened([&](bool) {
      if (!basis(T, true) || !basis(T, false))
        return false;
      if (n(T) != z.a || z.f != z.g)
        return true;
      return some(I ^ T, [&](int j) {
        return basis(T, true, j | k) && basis(T, false, j | k);
      });
    });
  }
};
using Profile = array<int, 10>;
Profile coordinates(const Model &z, int i, int X) {
  return {z.a, z.m, z.mode, z.s.b, z.s.t, z.p, z.f, z.g, X, i};
}
struct Equal : Candidate {
  using Candidate::Candidate;
  bool stages(int T, int D, int inactive, int ordinary = 0, int strips = 0,
              int singleton = 0, bool dup = false) const {
    int limit = 0;
    if (singleton)
      for (int b = D; b; b &= b - 1)
        limit = max(limit, z.prefixCap(i, N, T ^ (b & -b), inactive, strips));
    return every(D, [&](int d) {
      return z.test(i, (T ^ d) | k, T, z.a, N, inactive, ordinary, strips,
                    singleton, limit, dup);
    });
  }
  bool relations(int T, int dx, int dy) const {
    if ((X & unit(dx)) || k == dy || n(X & dx) == 1)
      return false;
    int D = dx | dy, inactive = unit(dx) | unit(dy), both = T ^ inactive,
        others = I ^ T;
    if (!stages(T, D, inactive))
      return false;
    bool local = some(others, [&](int j) {
      return some(both, [&](int h) {
        return !!(j & X) == !!(h & X) && stages(T, D, inactive, 0, j | h);
      });
    });
    assert(!local);
    bool common = n(dx) == 2 && dx == dy;
    if (z.mode == 0 && !inactive && !common) {
      for (int e : {1, 256})
        if (!some(X & T,
                  [&](int h) { return stages(T, D, inactive, 0, e | h); }))
          return false;
    }
    int partners = common ? dx : 0;
    if (unit(dx) && n(dy) == 2 && (dy & dx))
      partners = dy ^ dx;
    if (unit(dy) && n(dx) == 2 && (dx & dy))
      partners = dx ^ dy;
    if ((others & X) && !((partners | inactive) & X))
      return false;
    int singleton = (partners || inactive) ? 0 : others;
    int freeX = both & ~(dx | partners), freeY = both & ~(dy | partners);
    auto fits = [&](int ordinary, int strips = 0, bool dup = false) {
      return stages(T, D, inactive | (partners ? 0 : others), ordinary, strips,
                    singleton, dup);
    };
    if (!fits(0))
      return false;
    for (int high = both;; high = (high - 1) & both) {
      int mx = n(high & freeX), my = n(high & freeY);
      int marks = high & freeX & freeY, ordinary = both ^ high;
      bool allowed = z.u ? min(mx, my) <= 1 : max(mx, my) <= (z.mode ? 4 : 2);
      if (allowed && fits(ordinary)) {
        if (z.mode == 1 && n(marks) >= 3) {
          bool possible = fits(ordinary, 0, true);
          for (int e : {1, 256})
            possible |=
                some(marks, [&](int h) { return fits(ordinary, e | h); });
          if (possible)
            return true;
        } else if (z.mode == 0 && marks) {
          for (int e : {1, 256})
            if (fits(ordinary, e | (marks & -marks)))
              return true;
        } else
          return true;
      }
      if (!high)
        break;
    }
    return false;
  }
  bool solve(int T, bool collect) const {
    int del = 0;
    for (int r = T; r; r &= r - 1)
      if (stages(T, r & -r, 0))
        del |= r & -r;
    if (!(del & ~k))
      return false;
    bool found = false;
    for (int dx = del; dx; dx = (dx - 1) & del)
      for (int dy = del; dy; dy = (dy - 1) & del)
        if (relations(T, dx, dy)) {
          if (!collect)
            return true;
          assert(z.a == 3 && z.mode == 1 && z.s.b == 26 &&
                 (z.s.t == 0 || z.s.t == 3));
          assert(z.p == 44 && dx == dy && n(dx) == 2);
          assert(!stages(T, dx, 0, 0, dx));
          assert(
              every(I ^ T, [&](int j) { return !stages(T, dx, 0, 0, 0, j); }));
          found = true;
        }
    return found;
  }
};
using Masks = bitset<256>;
struct Join {
  int A, T;
};
struct Unequal : Candidate {
  using Candidate::Candidate;
  vector<Join> choices[2];
  int strip = 0;
  bool gather(bool zero) {
    Masks overlap;
    overlap.set();
    for (int side = 0; side < 2; side++) {
      Masks covered;
      choices[side].clear();
      int rank = side ? z.g : z.f;
      for (int A = I; A; A = (A - 1) & I)
        if (n(A) == rank) {
          if (side ? !(A & k) : (!(A & X) || bool(A & k) == zero))
            continue;
          for (int T = A | k; T <= I; T += 2)
            if ((T & A) == A && (T & k) && (T & X) && n(T) >= z.a &&
                n(T) <= z.m) {
              if (z.test(i, A | k, T, rank, N, zero ? k : 0)) {
                choices[side].push_back({A, T});
                covered.set(T);
              }
            }
        }
      overlap &= covered;
      if (overlap.none())
        return false;
    }
    strip = 0;
    for (int j = 1; j < 8; j++)
      if (z.caps(i, N, 0, zero ? k : 0, bit(j)))
        strip |= bit(j);
    return true;
  }
  bool stable(bool zero, int ordinary, bool collect) const {
    int inactive = zero ? k : 0;
    if ((ordinary & inactive) != inactive || !z.caps(i, N, ordinary, inactive))
      return false;
    int high = I ^ ordinary;
    vector<Join> pool[2];
    Masks alive;
    alive.set();
    for (int side = 0; side < 2; side++) {
      Masks extensions;
      int rank = side ? z.g : z.f;
      for (auto [A, T] : choices[side])
        if (alive[T]) {
          int needed = n(T) == z.a ? high & ~T : 0;
          if ((needed & ~strip) ||
              !z.test(i, A | k, T, rank, N, inactive, ordinary, needed))
            continue;
          pool[side].push_back({A, T});
          extensions.set(T);
        }
      alive &= extensions;
      if (alive.none())
        return false;
    }
    Masks valid[2];
    valid[0].set();
    valid[1].set();
    bool changed = true;
    while (changed) {
      changed = false;
      for (int side = 0; side < 2; side++) {
        int covers[256]{};
        Masks bases, extensions;
        for (auto [A, T] : pool[side])
          if (alive[T] && valid[side][A]) {
            covers[A] |= T;
            extensions.set(T);
            bases.set(A);
          }
        if (extensions.none())
          return false;
        for (int A = I; A; A = (A - 1) & I)
          if (bases[A]) {
            bool reject = !side && n(A & X) == 1 && !bases[A ^ X];
            if ((side || !zero) && (high & ~covers[A] & ~strip))
              reject = true;
            if (reject) {
              valid[side].reset(A);
              changed = true;
            }
          }
        if ((alive & extensions) != alive) {
          alive &= extensions;
          changed = true;
        }
      }
    }
    if (!collect)
      return true;
    assert(z.a == 4 && z.m == 5 && z.mode == 0 && z.f == 4 && z.g == 3 &&
           z.s.b == 28 && z.s.t == 0);
    assert(i == 7 && !zero);
    for (auto [A, T] : pool[1])
      if (alive[T] && valid[1][A])
        assert(A == 146);
    if (z.p == 42) {
      assert(X == 80 && (high & 44));
    } else {
      assert(z.p == 44 && X == 66 && ordinary == 44);
      assert(alive.count() == 1 && alive[210]);
    }
    return true;
  }
  bool solve(bool collect) {
    bool found = false;
    for (bool zero : {false, true})
      if (gather(zero))
        for (int ordinary = 0; ordinary <= I; ordinary += 2)
          if (stable(zero, ordinary, collect)) {
            if (!collect)
              return true;
            found = true;
          }
    return found;
  }
};
struct Counts {
  long long preliminary = 0, equal = 0, unequal = 0, larger = 0, small = 0;
};
int main() {
  set<Profile> remaining;
  map<Profile, int> equal;
  Counts counts[8][8]{};
  for (int m = 3; m <= 7; m++)
    for (int a = 2; a < m; a++)
      for (int mode = 0; mode <= 4; mode++) {
        auto &total = counts[a][m];
        for (int b = 23; b <= 28; b++)
          for (int band = 0; band < 4; band++) {
            Shape layout(b, band);
            for (int p = 8 * m - a + 1; p <= 211; p++) {
              Model broad(layout, p, a, m, a, a, mode);
              if (broad.qx < 1)
                continue;
              if (11 * p > a * (64 + broad.qy) + (7 - a) * (p + a) +
                               2 * broad.J + 17 + 20 * a + 40)
                continue;
              for (int g = 2; g <= a; g++)
                for (int f = 2; f <= a; f++)
                  if (max(f, g) == a) {
                    Model z(layout, p, a, m, f, g, mode);
                    if (min(z.qx, z.qy) < 1)
                      continue;
                    for (int T = I; T; T = (T - 1) & I)
                      if (n(T) >= a && n(T) <= m) {
                        for (int anchors = T; anchors; anchors &= anchors - 1) {
                          int i = low(anchors);
                          Candidate coarse(z, i, I);
                          if (!coarse.basis(T, true))
                            continue;
                          total.preliminary++;
                          for (int X = I; X; X = (X - 1) & I)
                            if (n(X) == 2 && !(X & bit(i)) && (T & X)) {
                              Candidate u(z, i, X);
                              if (!u.initial(T))
                                continue;
                              if (m >= a + 2) {
                                total.larger++;
                                continue;
                              }
                              auto key = coordinates(z, i, X);
                              if (f != g) {
                                remaining.insert(key);
                                total.unequal++;
                                continue;
                              }
                              if (n(T) == a) {
                                total.small++;
                                continue;
                              }
                              total.equal++;
                              Equal match(z, i, X);
                              if (match.screened(
                                      [&](bool collect) {
                                        return match.solve(T, collect);
                                      },
                                      true)) {
                                assert(!equal.count(key));
                                equal[key] = T;
                              }
                            }
                        }
                      }
                  }
            }
          }
      }
  cout << "a m preliminary larger small_equal full_equal unequal\n";
  for (int m = 3; m <= 7; m++)
    for (int a = 2; a < m; a++) {
      auto record = counts[a][m];
      cout << a << " " << m << " " << record.preliminary << " " << record.larger
           << " " << record.small << " " << record.equal << " "
           << record.unequal << "\n";
      assert(!record.larger && !record.small);
    }
  cout << "equal records " << equal.size() << "\n";
  assert(equal.size() == 13);
  for (auto [key, T] : equal) {
    for (int v : key)
      cout << v << " ";
    cout << T << "\n";
  }
  set<Profile> unequal;
  for (auto key : remaining) {
    auto [a, m, mode, b, band, p, f, g, X, i] = key;
    Shape layout(b, band);
    Model z(layout, p, a, m, f, g, mode);
    Unequal test(z, i, X);
    if (test.screened([&](bool collect) { return test.solve(collect); }, true))
      unequal.insert(key);
  }
  cout << "unequal profiles " << remaining.size() << " records "
       << unequal.size() << "\n";
  for (auto key : unequal) {
    for (size_t j = 0; j < key.size(); j++)
      cout << (j ? " " : "") << key[j];
    cout << "\n";
  }
  assert(unequal.size() == 2);
  cout << "terminal extension and anchor conditions verified\n";
}
