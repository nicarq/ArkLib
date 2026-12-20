#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
constexpr int EP = 257, INNER = 254, ALL = 511;
int sizeM(int s) { return __builtin_popcount(s); }
template <class F> void sub(int S, F yield) {
  int t = S;
  do {
    yield(S ^ t);
    if (!t)
      break;
    t = (t - 1) & S;
  } while (true);
}
using Profile = array<int, 13>;
void assignments(vector<int> groups, int todo, int X, vector<Profile> &list,
                 int limit) {
  if (todo) {
    int i = todo & -todo;
    assignments(groups, todo - i, X, list, limit);
    for (int &g : groups) {
      g += i;
      assignments(groups, todo - i, X, list, limit);
      g -= i;
    }
    groups.push_back(i);
    assignments(groups, todo - i, X, list, limit);
    return;
  }
  int k = groups.size();
  if (k < 2)
    return;
  int n = 0, live = 0, small = 20;
  Profile r{};
  for (int s : groups) {
    live |= s;
    small = min(small, sizeM(s));
    if (s & EP)
      n += sizeM(s) == 2;
    for (int j = 0; j < 9; j++)
      if (s >> j & 1)
        r[j] = s;
  }
  if (sizeM(live & X) < limit || (k <= 6 && small == 1) || (k <= 3 && n))
    return;
  r[9] = live;
  for (int m = 1; m < 1 << k; m++) {
    int keep = 0;
    for (int j = 0; j < k; j++)
      if (m >> j & 1)
        keep |= groups[j];
    if (limit == 2 ? sizeM(keep) != 4 || (keep & EP) != EP
                   : sizeM(keep & X) < 3)
      continue;
    r[10] = keep;
    for (int t = k; t >= 2; t--) {
      if (t > sizeM(X) || (k >= 7 && t > 2) || (n && k == t) ||
          (t == 2 && sizeM(m) < k - 1))
        continue;
      r[11] = t;
      list.push_back(r);
    }
  }
}
struct RowOption {
  int front, back, fee, width, exclusive, count;
};
struct Grid {
  vector<RowOption> row[9];
  array<int, 212> cost[9][9];
  Grid(int block, int band, int mask) {
    map<int, vector<int>> labels;
    int index[9][256], base = 256 * (8 * block - 124) - 16768;
    bool outside[256];
    fill(outside, outside + 256, true);
    for (int i = 0; i <= 8; i++) {
      if (mask >> i & 1)
        for (int x = max(0, 8 * i - 4); x < min(64, 8 * i + 4); x++)
          outside[band * 64 + x] = false;
      for (int c = 0; c < 256; c++) {
        int pos = 256 * i + c;
        index[i][c] = (pos + base + 5500) / 11 - 500;
        if (pos + base >= 0)
          labels[index[i][c]].push_back(pos);
      }
    }
    for (int i = 0; i <= 8; i++) {
      vector<int> cut, complete;
      for (auto &[label, cols] : labels) {
        int length = 0, fee = 0;
        for (int y : cols)
          if (y / 256 == i) {
            length++;
            fee += outside[y % 256];
          }
        if (length == 11)
          complete.push_back(fee);
        else if (length)
          cut.push_back(label);
      }
      sort(complete.begin(), complete.end());
      for (int selection = 0; selection < 1 << cut.size(); selection++) {
        RowOption x{};
        x.count = sizeM(selection);
        for (int j = 0; j < int(cut.size()); j++)
          if (selection >> j & 1) {
            auto &cells = labels[cut[j]];
            bool shared = false;
            int length = 0;
            for (int y : cells) {
              if (y / 256 < i) {
                shared = true;
                x.front = 1;
              } else if (y / 256 > i) {
                shared = true;
                x.back = 1;
              } else {
                length++;
                x.fee += outside[y % 256];
              }
            }
            if (!shared)
              x.exclusive += length;
            x.width += length;
          }
        x.count -= x.back;
        row[i].push_back(x);
        for (int fee : complete) {
          x.count++;
          x.width += 11;
          x.exclusive += 11;
          x.fee += fee;
          row[i].push_back(x);
        }
      }
      for (int j = 0; j < i; j++) {
        map<pair<int, int>, array<int, 2>> segments;
        for (int c = 0; c < 256; c++) {
          auto &g = segments[{index[i][c], index[j][c]}];
          g[0]++;
          g[1] += outside[c];
        }
        vector<array<int, 2>> v;
        for (auto &[key, z] : segments)
          v.push_back(z);
        vector<int> price;
        for (int k = 0; k < int(v.size()); k++) {
          if (k != 0 && k + 1 < int(v.size()) && v[k][0] <= 3 &&
              v[k][0] + v[k + 1][0] == 11 && v[k][1] + v[k + 1][1] == 11) {
            price.push_back(v[k][1] + 1);
            price.push_back(v[k + 1][1] - 1);
            k++;
          } else
            price.push_back(v[k][1]);
        }
        sort(price.begin(), price.end());
        int n = 1, z = 0;
        for (int q = 0; q <= 211; q++) {
          while (n <= int(price.size()) && z + price[n - 1] <= q)
            z += price[n++ - 1];
          cost[i][j][q] = n;
        }
      }
    }
  }
};
struct Checker {
  const Grid &K, &V;
  int X, n, p, q;
  int mat[9][2][4][3][4];
  Checker(const Grid &k, const Grid &v, int x, int p, int q)
      : K(k), V(v), X(x), n(sizeM(x)), p(p), q(q) {
    for (int i = 0; i <= 8; i++)
      for (int zone = 0; zone <= 1; zone++)
        for (int t = 0; t < 4; t++)
          for (int type = 0; type < 3; type++) {
            auto &m = mat[i][zone][t][type];
            fill(m, m + 4, -500);
            for (auto z : (zone ? V : K).row[i]) {
              if (z.fee > q - t || (type == 1 && z.width > p) ||
                  (type == 2 && z.width > 15))
                continue;
              if ((i == 0 || i == 8) && z.exclusive > p + n)
                continue;
              int &a = m[2 * z.back + z.front];
              a = max(a, z.count);
            }
          }
  }
  bool pass(const Profile &s, int local = 0, int inactive = 0,
            int dups = 0) const {
    int rank = s[11], moving = s[10], rowmask = s[9], rest = rowmask ^ moving;
    if (rank > q)
      return false;
    if (local && rank > 1) {
      set<int> group;
      for (int i = 0; i < 9; i++)
        if (local >> i & 1)
          group.insert(s[i]);
      if (group.size() > 1)
        return false;
    }
    if (inactive && rank > 1 && (EP & rowmask))
      return false;
    auto check = [&](int excluded, int group, bool full, int upper) {
      int empty = 0, filled = -500;
      for (int i = 8; i >= 0; i--) {
        int bit = 1 << i;
        if (excluded & bit) {
          filled = -500;
          continue;
        }
        int v = 0, d = 0;
        if (!dups) {
          if (!(bit & rowmask)) {
            v = 1;
            d = rank;
          } else if (bit & group) {
            v = 1;
            d = rank - 1;
          } else if (full)
            v = 1;
          else if (rest & bit)
            d = 1;
        } else if (!((X ^ dups) & bit) && !(EP & bit))
          d = 1;
        int type = (local | dups) & bit             ? 2
                   : (inactive | (INNER ^ X)) & bit ? 1
                                                    : 0;
        const auto &m = mat[i][v][min(d, 3)][type];
        int l = max(m[0] + empty, m[2] + filled),
            r = max(m[1] + empty, m[3] + filled);
        empty = l;
        filled = r;
      }
      return upper + empty >= p;
    };
    for (int i = 8; i >= 1; i--)
      if (moving >> i & 1)
        for (int j = i - 1; j >= 0; j--)
          if (moving >> j & 1) {
            int pair = (1 << i) | (1 << j);
            int upper = K.cost[i][j][q];
            bool same = s[i] == s[j];
            if (!dups) {
              if (same)
                upper = min(upper, V.cost[i][j][q - rank + 1]);
              if (pair == local)
                upper = min(upper, 5);
            }
            if (!check(pair, s[i] | s[j], rank == 2 && !same, upper))
              return false;
            if ((rank == 3 || (rank == 2 && sizeM(moving & INNER) == 2)) &&
                sizeM(rest) == 2) {
              int a = __builtin_ctz(rest), b = 31 - __builtin_clz(rest);
              if (s[a] == s[b] && !check(pair | rest, s[i] | s[j], false,
                                         upper + V.cost[b][a][q - rank + 1]))
                return false;
            }
          }
    return true;
  }
};
void run(int limit) {
  map<array<int, 3>, array<long long, 3>> results;
  for (int X = 2; X <= INNER; X += 2) {
    int n = sizeM(X);
    if (n < (limit == 2 ? 2 : 4))
      continue;
    vector<Profile> profiles;
    if (n != 7)
      assignments({}, X | EP, X, profiles, limit);
    sub(X, [&](int triple) {
      if (sizeM(triple) == limit) {
        Profile s{};
        for (int j = 0; j < 9; j++)
          s[j] = X | EP;
        s[9] = X | EP;
        s[10] = limit == 2 ? triple | EP : triple;
        s[11] = 1;
        profiles.push_back(s);
      }
    });
    for (int block = 28; block >= 23; block--)
      for (int band = 3; band >= 0; band--) {
        Grid K(block, band, ALL), V(block, band, X | EP);
        for (int c : {2, 1}) {
          auto run = [&](int d, int b) {
            int rank = n - d + b, base = 7 * rank + 4 * c;
            auto &total = results[{int(d > 0), n, c}];
            for (int p = 211; p > base; p--) {
              int q = p - base;
              Checker check(K, d ? K : V, X, p, q);
              auto call = [&](const Profile &s, int D) {
                total[0]++;
                if (!check.pass(s, 0, 0, D))
                  return;
                total[1]++;
                if (c == 2) {
                  assert(limit == 2 && block == 28 && band == 0 && D == 80 &&
                         X == 218 && s[10] == 393 && p == 41 && q == 5);
                  map<int, int> widths;
                  for (int j = 0; j < 256; ++j)
                    widths[((8 * block - 124 + 4) * 256 + j - 16768) / 11]++;
                  for (auto [label, width] : widths)
                    assert(width >= 3);
                  total[2]++;
                  cout << "tail " << limit << " " << block << " " << band << " "
                       << X << " " << D << " " << s[10] << " " << p << "\n";
                  return;
                }
                if (limit == 2 && !D)
                  assert(n > 4 || (n == 4 && s[11] > 1));
                Checker smaller(K, d ? K : V, X, p, q - 1);
                bool fixed = limit == 3 && smaller.pass(s, 0, EP, D),
                     local = false;
                for (int i = 0; i < 8; i++)
                  for (int j = i + 1; j <= 8; j++)
                    if ((i == 0 || j == 8) && ((X ^ D) | EP) >> j & 1 &&
                        ((X ^ D) | EP) >> i & 1) {
                      local |= check.pass(s, (1 << i) | (1 << j), 0, D);
                    }
                assert(!local);
                if (!fixed)
                  return;
                assert(D && block == 28 && band == 0 && p == 34 && d == 2 &&
                       q == 2);
                total[2]++;
                cout << "tail " << limit << " " << block << " " << band << " "
                     << X << " " << D << " " << s[10] << " " << p << "\n";
              };
              if (!d) {
                for (auto &s : profiles)
                  call(s, 0);
                continue;
              }
              sub(X, [&](int D) {
                if (sizeM(D) != d)
                  return;
                sub(X ^ D, [&](int T) {
                  if (sizeM(T) != limit)
                    return;
                  Profile s{};
                  s[10] = limit == 2 ? T | EP : T;
                  s[11] = 1;
                  call(s, D);
                });
              });
            }
          };
          run(0, 0);
          for (int d = n - 3; d >= 2; d--)
            for (int t = d / 2; t >= 1; t--)
              run(d, t);
        }
      }
  }
  for (auto [k, z] : results)
    cout << "count " << limit << " " << k[0] << " " << k[1] << " " << k[2]
         << " " << z[0] << " " << z[1] << " " << z[2] << "\n";
}

int main() {
  run(3);
  run(2);
}
