#include "cross.hpp"
struct Reverse {
  struct CutChoice {
    int rear = 0, front = 0, added = 0, q = 0;
    int lane[9]{};
  };
  vector<CutChoice> cuts[9];
  int affordable[9][212]{};
  const Grid &grid;
  Reverse(const Grid &g) : grid(g) {
    for (int i = 0; i <= 8; i++) {
      for (int q = 0; q <= 211; q++) {
        int room = q;
        for (int fee : g.cost[i])
          if ((room -= fee) >= 0)
            affordable[i][q]++;
      }
      vector<Fragment> local;
      for (auto &f : g.boundary)
        if (f.lanes[i])
          local.push_back(f);
      for (int choice = 0; choice < 1 << local.size(); choice++) {
        CutChoice d;
        for (int j = 0; j < int(local.size()); j++)
          if (choice >> j & 1) {
            auto &f = local[j];
            int other = f.touched ^ (1 << i);
            int k = other ? __builtin_ctz(other) : i;
            d.front |= k < i;
            d.rear |= k > i;
            d.added += k <= i;
            d.q += f.outside[i];
            d.lane[k] = f.lanes[i];
          }
        cuts[i].push_back(d);
      }
    }
  }
  int project(int price, int M, int pair, const Numbers &stage,
              const Numbers &width) const {
    array<int, 2> old{0, -999};
    for (int i = 8; i >= 0; i--) {
      if (has(pair, i)) {
        old[1] = -999;
        continue;
      }
      array<int, 2> now{-999, -999};
      int q = price - (has(ins, i) && !has(M, i));
      for (auto &c : cuts[i]) {
        if (c.q > q || old[c.rear] < 0)
          continue;
        int space = width[i] - c.lane[i];
        if (c.front && stage[i] <= stage[i - 1])
          space -= c.lane[i - 1];
        if (c.rear && stage[i] <= stage[i + 1])
          space -= c.lane[i + 1];
        if (space < 0)
          continue;
        int n = old[c.rear] + c.added + min(space / 11, affordable[i][q - c.q]);
        now[c.front] = max(now[c.front], n);
      }
      old = now;
    }
    return old[0];
  }
  int b(int T, int i) const {
    int n = 0;
    for (auto &f : grid.boundary)
      if (f.lanes[i] && !(T & f.touched))
        n += 11 - f.lanes[i];
    return n;
  }
};
struct Replay {
  const Reverse &r;
  int a, mode, p, Q, M;
  int endpoints() const {
    if (mode == 2)
      return p + a + 5;
    if (mode == 3)
      return p + a + 1;
    if (mode == 0 && a >= 4)
      return p + 1;
    return p + a;
  }
  int check(int A, int T, int x, int forced = 0, bool hold = false) const {
    Numbers stage{}, cost{};
    for (int i = 8; i >= 0; i--) {
      if (has(A, i)) {
        cost[i] = 256;
        stage[i] = 0;
      } else if (has(T, i)) {
        cost[i] = p + a;
        stage[i] = 1;
      } else {
        stage[i] = 2;
        int limit = has(ins, i) ? p + (a == 5 || (!mode && a == 4) ? 1 : a)
                                : endpoints();
        if (!x)
          limit = 0;
        else if (!mode || has(ins, i))
          limit = min(limit, x + (x + r.b(T, i)) / 10);
        cost[i] = limit;
      }
      if (has(forced, i))
        cost[i] = 15;
    }
    if (hold && (M & forced))
      return 5 + r.project(Q, M, forced, stage, cost);
    int best = p;
    for (int j = 7; j >= 1; j--)
      if (has(M, j))
        for (int i = j - 1; i > 0; i--)
          if (has(M, i)) {
            int pair = (1 << i) | (1 << j);
            int u = r.grid.partial[i][j][Q];
            if (hold) {
              u += 5;
              pair |= forced;
            }
            best = min(best, u + r.project(Q, M, pair, stage, cost));
          }
    return best;
  }
  bool basis(int A, int T) const {
    int rank = check(A, T, 0);
    return check(A, T, rank + (!mode && a >= 4 ? 7 - a : 6)) >= p;
  }
};
int main(int argc, char **) {
  for (int a = 5; a >= 2; a--)
    for (int mode = 4; mode >= 0; mode--) {
      int examined = 0, basic = 0, choices = 0, left = 0, pairs = 0;
      int gain = mode == 2 || mode == 3;
      int c = mode == 0 ? 0 : mode == 1 || mode == 2 ? 1 : 2;
      for (int b = 28; b >= 23; b--)
        for (int k = 3; k >= 0; k--) {
          Grid g(b, k);
          Reverse r(g);
          for (int p = 211; p >= 1; p--) {
            int Q = p + a + gain - 48 - 4 * c;
            if (Q <= 0)
              break;
            for (int M = ins; M; M = (M - 1) & ins) {
              if (bits(M) < 3)
                continue;
              Replay u{r, a, mode, p, Q, M};
              examined++;
              if (u.check(ins, ins, 256) < p)
                continue;
              if (mode == 2 && u.check(ins, ins, 256, 257, true) < p)
                continue;
              basic++;
              int options = 0;
              for (int missing = 1; missing <= 7; missing++) {
                int T = ins ^ (1 << missing), found = 0;
                for (int A = 2; A <= ins; A += 2)
                  if (bits(A) == a && !(A & ~T) && (A & M) && u.basis(A, T)) {
                    found |= A;
                    if ((found & M & T) == (M & T))
                      break;
                  }
                if (M & T & ~found)
                  continue;
                choices++;
                options |= 1 << missing;
              }
              if (!options)
                continue;
              left++;
              if (argc > 1)
                cout << "case " << a << " " << mode << " " << b << " " << k
                     << " " << p << " " << M << " " << options << "\n";
              for (int first = 0; first < 8; first++)
                for (int j = first + 1; j <= 8; j++) {
                  int S = (1 << first) | (1 << j);
                  if (S == 257 || ((S & 257) == 0 && bits(S & M) == 1))
                    continue;
                  pairs++;
                  assert(u.check(ins, ins, 256, S) < p ||
                         u.check(ins, ins, 256, S, true) < p);
                }
            }
          }
        }
      cout << "count " << a << " " << mode << " " << examined << " " << basic
           << " " << choices << " " << left << " " << pairs << endl;
    }
}
