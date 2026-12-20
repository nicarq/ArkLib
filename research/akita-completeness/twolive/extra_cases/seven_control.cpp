#include "cross.hpp"
struct Check {
  const Grid &g;
  int mode, a, p, Q, J;
  int duplicate_cost(int held, int M, int A, int low, int x) const {
    int avail = 0;
    Numbers cap{}, budget{}, orders{};
    for (int i = 0; i < 9; i++) {
      budget[i] = Q - (M && has(ins, i) && !has(M, i));
      orders[i] = !has(ins, i) ? 2 : has(A, i) ? 0 : 1;
      if (has(ins, i))
        cap[i] = has(low, i) ? p + 1 : has(A, i) ? 256 : p + a;
      else {
        int missing = 0;
        for (auto &f : g.boundary)
          if (f.lanes[i] && !(f.touched & ins))
            missing += 11 - f.lanes[i];
        cap[i] = x == 0 ? 0 : min(J, x + (x + missing) / 10);
      }
    }
    for (int k = 0; k < int(g.boundary.size()); k++)
      if (!(g.boundary[k].touched & held))
        avail |= 1 << k;
    int best = 0;
    for (int state = avail;; state = (state - 1) & avail) {
      Numbers room = cap, price = budget;
      for (int u = state; u; u &= u - 1) {
        auto &f = g.boundary[__builtin_ctz(u)];
        int first = 3;
        for (int t = f.touched; t; t &= t - 1)
          first = min(first, orders[__builtin_ctz(t)]);
        for (int t = f.touched; t; t &= t - 1) {
          int i = __builtin_ctz(t);
          price[i] -= f.outside[i];
          if (orders[i] == first)
            room[i] -= f.lanes[i];
        }
      }
      int count = bits(state);
      for (int i = 8; i >= 0; i--)
        if (!has(held, i)) {
          if (price[i] < 0 || room[i] < 0) {
            count = -1;
            break;
          }
          int k = 0;
          while (k < room[i] / 11 && k < int(g.cost[i].size()) &&
                 (price[i] -= g.cost[i][k]) >= 0)
            k++;
          count += k;
        }
      best = max(best, count);
      if (!state)
        break;
    }
    return best;
  }
  int total(int M, int A, int low, int x, int extra = 0) const {
    int best = p;
    for (int j = 7; j > 0; j--)
      if (has(M, j))
        for (int i = 1; i < j; i++)
          if (has(M, i)) {
            int r = g.partial[i][j][Q] + (extra ? 5 : 0);
            int b = duplicate_cost((1 << i) | (1 << j) | extra, M, A, low, x);
            best = min(best, r + b);
          }
    return best;
  }
  bool basis(int M, int A, int low) const {
    int x = mode ? 256 : total(M, A, low, 0) + (a >= 5 ? 8 - a : 7);
    return total(M, A, low, x) >= p;
  }
};
int main() {
  for (int a = 6; a >= 2; a--)
    for (int mode = 3; mode >= 0; mode--) {
      int tried = 0, basic = 0, stationary = 0, tails = 0, finals = 0;
      for (int b = 28; b >= 23; b--)
        for (int k = 3; k >= 0; k--) {
          Grid g(b, k);
          int c = mode == 0 ? 0 : mode == 3 ? 2 : 1;
          for (int p = 211; p >= 1; p--) {
            int Q = p + a + (mode >= 2) - 56 - 4 * c;
            if (Q <= 0)
              break;
            int J = p + a + (mode == 2 ? 5 : mode == 3 ? 1 : 0);
            if (!mode && a >= 5)
              J = p + 1;
            Check t{g, mode, a, p, Q, J};
            int blocked[9]{};
            for (int i = 1; i <= 7; i++)
              for (int j = i + 1; j <= 7; j++) {
                if (t.duplicate_cost((1 << i) | (1 << j), 0, ins, 0, 256) +
                        g.partial[i][j][Q] <
                    p)
                  blocked[i] |= 1 << j;
              }
            for (int M = ins; M; M = (M - 1) & ins) {
              if (bits(M) < 3)
                continue;
              tried++;
              bool ok = true;
              for (int i = 1; i <= 7; i++)
                if (has(M, i) && (blocked[i] & M)) {
                  ok = false;
                  break;
                }
              if (!ok)
                continue;
              basic++;
              if (t.total(M, ins, 0, 256) < p)
                continue;
              stationary++;
              vector<int> list;
              int omitted = 0;
              for (int T = ins; T; T = (T - 1) & ins) {
                if (bits(T) != 7 - a || !(M & ~T))
                  continue;
                int A = ins ^ T;
                if (t.basis(M, A, 0)) {
                  list.push_back(A);
                  omitted |= T;
                }
              }
              int covered = 0;
              for (int A : list)
                covered |= A;
              if (M & ~covered)
                continue;
              tails++;
              cout << "tail " << mode << " " << a << " " << b << " " << k << " "
                   << p << " " << M;
              for (int A : list)
                cout << " " << A;
              cout << endl;
              if (mode == 2)
                assert(t.total(M, ins, 0, 256, 257) < p);
              else {
                assert(!mode && a == 6 && bits(M) == 3 && !(omitted & ~M));
                for (int i = 1; i <= 7; i++)
                  if (!has(M, i))
                    for (int j = 1; j < i; j++)
                      if (!has(M, j))
                        for (int A : list) {
                          finals++;
                          assert(!t.basis(M, A, (1 << i) | (1 << j)));
                        }
              }
            }
          }
        }
      cout << "count " << mode << " " << a << " " << tried << " " << basic
           << " " << stationary << " " << tails << " " << finals << endl;
    }
}
