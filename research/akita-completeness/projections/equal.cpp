#include "caps.hpp"

enum Pattern {
  singles,
  mixed,
  common,
  independent,
  localGain,
  fullGain,
  patternCount
};
struct Case {
  int u, c, maxMarks;
  bool pair;
};
constexpr Case constraints[patternCount] = {{0, 0, 2, false}, {0, 1, 3, false},
                                            {0, 1, 3, true},  {0, 2, 4, false},
                                            {1, 1, 1, true},  {1, 2, 1, false}};
using Assignment = array<int, 4>;
using Histogram = map<array<int, 5>, long long>;
struct Stats {
  long long profiles = 0, initial = 0, after = 0;
  Histogram histogram;
};
struct Profile {
  const Graph &g;
  int a, p, extra, special;
  Profile(const Graph &g, int a, int p)
      : g(g), a(a), p(p), extra(p - g.outside - 7 * a) {
    int t = (g.H + 20) / 11;
    special = t + 1 + (t + 21) / 10;
  }

  bool fits(const Assignment &record, int mode, int fixed,
            int moved = -1) const {
    int T = record[0], reps = record[1], D = record[2], X = record[3];
    const Case &rule = constraints[mode];
    int slack = extra + rule.u - 4 * rule.c;
    if (slack < 0 || (fixed && slack == 0))
      return false;
    int C = g.inside ^ (T | D);
    Limits limit(g.H);
    int ends =
        mode == singles ? p + 1 : p + a + (rule.u ? (rule.pair ? 5 : 1) : 0);
    limit.first[0] = limit.first[8] = ends;
    limit.stage[0] = limit.stage[8] = 3;
    if (rule.pair) {
      limit.first[0] = special;
      limit.stage[0] = 4;
    }
    eachbit(g.inside, [&](int i) {
      int x = 1 << i;
      if (x & (reps | D))
        limit.whole[i] = 15;
      else if (x & C)
        limit.whole[i] = p;
      else if (!(X & x))
        limit.whole[i] = p + 1;
    });
    int rank = min(p, touching(g, T, limit.whole));
    eachbit(C | D, [&](int i) {
      int l = rank + a;
      limit.stage[i] = 1;
      limit.first[i] =
          moved < 0 ? min(p + 1, l + (l + omitted(g, T, i)) / 10) : p + 1;
      if (D >> i & 1)
        limit.first[i] = min(limit.first[i], special);
    });
    eachbit(fixed, [&](int i) {
      limit.whole[i] = min(p, rank + (rank + omitted(g, T, i)) / 10);
      if (g.outside + slack < 8) {
        int l = 2 * (a + rule.u);
        limit.whole[i] = min(limit.whole[i], l + (l + omitted(g, 0, i)) / 10);
      }
    });
    if (moved >= 0) {
      limit.first[moved] = p + a + 3;
      limit.stage[moved] = 2;
    }
    return limit.upper(g) >= p;
  }
  bool valid(const Assignment &record, int mode, int fixed = 0) const {
    int marks = countset(record[3]), bound = constraints[mode].maxMarks;
    if (marks > bound || !fits(record, mode, fixed))
      return false;
    if ((mode == singles || mode == mixed) && marks == bound) {
      for (int x = record[3]; x; x &= x - 1)
        if (!fits(record, mode, fixed, lowidx(x)))
          return false;
    }
    return true;
  }
  bool relaxed(int T) const {
    Limits limit(g.H);
    int rank = min(p, touching(g, T, limit.whole));
    limit.stage[0] = limit.stage[8] = 3;
    limit.first[0] = limit.first[8] = p + a + (extra >= 3 ? 5 : 0);
    eachbit(g.inside ^ T, [&](int i) {
      limit.stage[i] = 1;
      int l = rank + a;
      limit.first[i] = min(p + 1, l + (l + omitted(g, T, i)) / 10);
    });
    return limit.upper(g) >= p;
  }
  void run(Stats &stats) const {
    stats.profiles++;
    map<Assignment, int> keep;
    for (int T : g.bases[a]) {
      if (!relaxed(T))
        continue;
      eachsub(g.inside ^ T, [&](int D) {
        eachsub(D ? T : 0, [&](int reps) {
          if (countset(reps) > countset(D) || bool(D) != bool(reps))
            return;
          eachsub(T ^ reps, [&](int X) {
            Assignment record{T, reps, D, X};
            for (int k = 0; k < patternCount; k++)
              if (valid(record, k))
                keep[record] |= 1 << k;
          });
        });
      });
    }
    stats.initial += keep.size();
    while (!keep.empty()) {
      map<Assignment, int> after;
      for (auto entry : keep) {
        const auto &record = entry.first;
        int T = record[0], reps = record[1], D = record[2], X = record[3];
        bool ok = true;
        int seen = 0;
        eachbit(D, [&](int j) {
          int partners = 0;
          eachbit(reps, [&](int i) {
            int w = (1 << i) | (1 << j);
            if (keep.count({T ^ w, reps ^ w, D ^ w, X}))
              partners |= 1 << i;
          });
          ok &= partners != 0;
          seen |= partners;
        });
        if (!ok || reps != seen)
          continue;
        int fixed = g.inside ^ T ^ D;
        eachbit(fixed, [&](int j) {
          eachbit(T ^ X ^ reps, [&](int i) {
            int w = (1 << i) | (1 << j);
            if (keep.count({T ^ w, reps, D, X}))
              fixed &= ~(1 << j);
          });
        });
        eachbit(entry.second, [&](int mode) {
          if (valid(record, mode, fixed))
            after[record] |= 1 << mode;
        });
      }
      bool stable = after.size() == keep.size();
      keep.swap(after);
      if (stable)
        break;
    }
    stats.after += keep.size();
    for (auto entry : keep) {
      auto &record = entry.first;
      eachbit(entry.second, [&](int mode) {
        stats.histogram[{a, mode, extra, countset(record[2]),
                         countset(record[3])}]++;
      });
    }
  }
};

int main() {
  Histogram expected{{{3, singles, 0, 0, 2}, 300},
                     {{3, singles, 1, 0, 2}, 10},
                     {{4, mixed, 4, 0, 3}, 132}};
  for (int a = 2; a <= 4; a++) {
    Stats stats;
    for (int b = 23; b <= 28; b++)
      for (int band = 0; band < 4; band++) {
        Graph g(511, b, band);
        for (int o = 0; 2 * o <= 9 * g.k + g.m - 77 * a; o++) {
          g.prepare(o);
          int top = g.top();
          for (int p = 7 * a + o; p <= top; p++)
            Profile(g, a, p).run(stats);
        }
      }
    cout << "rank " << a << " profiles " << stats.profiles << " assignments "
         << stats.initial << " after exchange " << stats.after << '\n';
    for (const auto &entry : stats.histogram) {
      auto [rank, mode, extra, duplicates, marks] = entry.first;
      cout << "rank " << rank << " mode " << mode << " extra " << extra
           << " duplicates " << duplicates << " marks " << marks << " count "
           << entry.second << '\n';
      assert(expected.at(entry.first) == entry.second);
      expected.erase(entry.first);
    }
  }
  assert(expected.empty());
}
