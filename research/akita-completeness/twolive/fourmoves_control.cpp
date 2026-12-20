#include "fourmoves.hpp"
#include <cstdint>
#include <set>

struct Fragment {
  int label, row, length, exterior, shoulder, kind;
};
struct Physical {
  vector<Fragment> pieces;
  map<int, int> rows;
  vector<int> cuts;
  array<vector<int>, 9> fees;
  Physical(int b, int band) {
    map<pair<int, int>, vector<int>> columns;
    for (int t = 0; t < 2304; t++) {
      int v = b * 2048 - 48512 + t;
      if (v < 0)
        continue;
      int row = t / 256;
      columns[{v / 11, row}].push_back(t % 256);
      rows[v / 11] |= 1 << row;
    }
    set<int> broken;
    for (const auto &entry : columns) {
      auto [id, r] = entry.first;
      const auto &slots = entry.second;
      int fee = 0;
      for (auto c : slots)
        fee += (c < 64 * band || c >= 64 * (band + 1));
      int w = slots.size(), k = -1, kind = 0;
      if (fee > 0 && fee < 11) {
        if (slots.front() == 0)
          k = 0;
        else if (slots.back() == 255)
          k = 3;
        else if (slots.front() < 64 * band)
          k = 1;
        else
          k = 2;
      }
      if (w == 11)
        fees[r].push_back(fee);
      else {
        broken.insert(id);
        kind = rows[id] == (1 << r) ? 4 : (slots.front() == 0 ? 1 : 2);
      }
      pieces.push_back({id, r, w, fee, k, kind});
    }
    for (auto &v : fees)
      sort(v.begin(), v.end());
    cuts.assign(broken.begin(), broken.end());
    assert(cuts.size() <= 10 && rows.size() <= 211);
  }
  int brute(const Model &z, int i, const V &stage, const V &first,
            const V &whole, int part, int stationary) const {
    int best = 0;
    vector<Fragment> edge;
    for (auto p : pieces)
      if (p.kind)
        edge.push_back(p);
    for (int selected = 0; selected < (1 << cuts.size()); selected++) {
      V a = first, w = whole, out{}, cond{}, taken{};
      bool valid = true;
      int total = 0;
      for (auto p : edge) {
        int id = lower_bound(cuts.begin(), cuts.end(), p.label) - cuts.begin();
        if (!((selected >> id) & 1))
          continue;
        int r = p.row, rs = rows.at(p.label);
        if (!(rs & part)) {
          valid = false;
          break;
        }
        if (p.kind != 1)
          total++;
        w[r] -= p.length;
        int earliest = stage[r];
        if (p.kind == 1)
          earliest = min(earliest, stage[r - 1]);
        if (p.kind == 2)
          earliest = min(earliest, stage[r + 1]);
        if (stage[r] == earliest)
          a[r] -= p.length;
        out[r] += p.exterior;
        if (!(rs & (1 << i)))
          cond[r] += p.exterior;
        taken[r] |= p.kind;
      }
      for (int r = 8; r >= 0 && valid; r--) {
        int budget = z.qy - cond[r];
        if (stationary & (1 << r))
          budget = min(budget, z.qx - 1 - out[r]);
        if (a[r] < 0 || w[r] < 0 || budget < 0) {
          valid = false;
          break;
        }
        int available = 0;
        for (int fee : fees[r])
          if ((budget -= fee) >= 0)
            available++;
        auto apply = [&](const Geometry *g, int paid) {
          if (!g)
            return;
          if (taken[r] & ~g->allow[r]) {
            valid = false;
            return;
          }
          assert(paid <= 10);
          available = min(available, g->full[r][paid]);
          if (available < 0)
            valid = false;
        };
        if (i != r)
          apply(z.geom, cond[r]);
        if (stationary & (1 << r))
          apply(z.station, out[r]);
        if (part & (1 << r))
          total += min(available, min(a[r], w[r]) / 11);
      }
      if (valid)
        best = max(best, total);
    }
    return best;
  }
};

struct Support {
  const Physical &p;
  int q, anchor, rows;
  const Geoms &proposed;
  vector<Fragment> usable;
  int possible[4] = {1, 1, 1, 1};
  int checks = 0;
  Support(const Physical &p, int q, int anchor, int rows, const Geoms &proposed)
      : p(p), q(q), anchor(anchor), rows(rows), proposed(proposed) {
    for (auto e : p.pieces)
      if ((rows & (1 << e.row)) && !(p.rows.at(e.label) & (1 << anchor))) {
        if (e.exterior > 0 && e.exterior <= q)
          possible[e.shoulder] |= 1 << e.exterior;
        usable.push_back(e);
      }
  }
  bool covered(const array<int, 4> &goal) const {
    array<array<int, 4>, 9> extent{};
    V cap{};
    vector<bool> live(usable.size(), true);
    for (size_t j = 0; j < usable.size(); j++) {
      auto e = usable[j];
      if (e.exterior > 0 && (e.shoulder < 0 || e.exterior > goal[e.shoulder]))
        live[j] = false;
    }
    for (;;) {
      extent = {};
      array<int, 4> achieved{};
      for (size_t j = 0; j < usable.size(); j++)
        if (live[j]) {
          auto e = usable[j];
          if (e.exterior == 0)
            continue;
          extent[e.row][e.shoulder] = e.exterior;
          achieved[e.shoulder] = max(achieved[e.shoulder], e.exterior);
        }
      if (achieved != goal)
        return false;
      for (int r = 8; r >= 0; r--) {
        int loss = 0;
        for (int k = 0; k < 4; k++)
          loss = max(loss, goal[k] - extent[r][k]);
        cap[r] = q - loss;
      }
      bool change = false;
      for (size_t j = usable.size(); j > 0; j--) {
        const auto &e = usable[j - 1];
        if (!live[j - 1] || !e.exterior)
          continue;
        if (e.exterior > cap[e.row] ||
            (j >= 2 && usable[j - 2].label == e.label &&
             usable[j - 2].exterior && !live[j - 2]) ||
            (j < usable.size() && usable[j].label == e.label &&
             usable[j].exterior && !live[j])) {
          live[j - 1] = false;
          change = true;
        }
      }
      if (!change)
        break;
    }
    V allowed{};
    array<vector<int>, 9> fees;
    for (size_t j = 0; j < usable.size(); j++)
      if (live[j]) {
        const auto &e = usable[j];
        if (e.kind)
          allowed[e.row] |= e.kind;
        else
          fees[e.row].push_back(e.exterior);
      }
    for (auto &v : fees)
      sort(v.begin(), v.end());
    for (const auto &g : proposed) {
      bool covers = true;
      for (int r = 0; r < 9 && covers; r++)
        if (r != anchor && (rows & (1 << r))) {
          if (allowed[r] & ~g.allow[r])
            covers = false;
          for (int spent = 0; spent <= cap[r] && covers; spent++) {
            int use = spent, rank = 0;
            for (int fee : fees[r]) {
              use += fee;
              if (use <= cap[r])
                rank++;
            }
            if (rank > g.full[r][spent])
              covers = false;
          }
        }
      if (covers)
        return true;
    }
    assert(false);
    return false;
  }
  void visit(array<int, 4> lengths = {}, int k = 3) {
    if (k < 0) {
      checks += covered(lengths);
      return;
    }
    for (int v = q; v >= 0; v--)
      if ((possible[k] >> v) & 1) {
        lengths[k] = v;
        visit(lengths, k - 1);
      }
  }
};

int single(int d) { return (d & (d - 1)) ? 0 : d; }
int dependency(int d, int support) { return (d & ~support) ? 0 : d; }
int partnerChecks() {
  int tested = 0;
  for (int t = 3; t <= 7; t++) {
    int mask = (1 << t) - 1;
    for (int dx = 1; dx <= mask; dx++)
      for (int dy = 1; dy <= mask; dy++) {
        int lx = single(dx), ly = single(dy);
        int pair = (dx == dy && n(dx) == 2) ? dx : 0;
        int exceptional = pair;
        if (lx && n(dy) == 2 && (lx & dy))
          exceptional |= dy ^ lx;
        if (ly && n(dx) == 2 && (ly & dx))
          exceptional |= dx ^ ly;
        for (int S = 1; S <= mask; S++) {
          int ax = dependency(dx, S), ay = dependency(dy, S);
          int both = S & ~(lx | ly);
          if (!(S & ~ay) && !(both & ~pair) && n(S) > bool(ax)) {
            assert(n(S) - bool(ax) == 1);
            assert(!(S & ~(pair | ly)));
            tested++;
          }
          if (!(S & ~ax) && !(both & ~pair) && n(S) > bool(ay)) {
            assert(n(S) - bool(ay) == 1);
            assert(!(S & ~(pair | lx)));
            tested++;
          }
          for (int u = both; u; u &= u - 1) {
            int h = u & -u;
            if ((both & ~(h | pair)) || (S & ~(ax | h)) || (S & ~(ay | h)))
              continue;
            if (!((ax | ay) & h))
              continue;
            assert(h & exceptional);
            tested++;
          }
        }
      }
  }
  return tested;
}

int main() {
  uint32_t seed = 729851;
  auto draw = [&](int m) {
    seed = seed * 1664525u + 1013904223u;
    return int((seed >> 8) % m);
  };
  int supports = 0, transfers = 0, families = 0;
  for (int b = 23; b <= 28; b++)
    for (int t = 0; t < 4; t++) {
      Shape shape(b, t);
      Physical physical(b, t);
      for (int q = 0; q <= 10; q++) {
        auto verify = [&](int anchor, int active) {
          const auto &geoms = possibleShapes(shape, q, anchor, active);
          Support test(physical, q, anchor, active, geoms);
          test.visit();
          assert(test.checks > 0);
          families++;
          supports += test.checks;
        };
        for (int i = 1; i <= 7; i++)
          verify(i, All);
        for (int X = 2; X <= I; X += 2)
          if (n(X) == 2)
            verify(unanchored, I ^ X);
      }
      for (int i = 1; i <= 7; i++)
        for (int X = 2; X <= I; X += 2)
          if (n(X) == 2 && !(X & (1 << i))) {
            for (int q : {1, 3, 6, 8, 9, 10, 11, 12, 17, 46}) {
              Model z(shape, q + 29, 3, 4, 3, 3, 0);
              assert(z.qx == q && z.qy == q);
              int stationary = I ^ X;
              if (q < 11) {
                const auto &p = possibleShapes(shape, q, i);
                z.geom = &p[draw(p.size())];
              }
              if (q <= 11) {
                const auto &p =
                    possibleShapes(shape, q - 1, unanchored, stationary);
                z.station = &p[draw(p.size())];
              }
              V stage{}, whole{}, first{};
              for (int r = 0; r < 9; r++) {
                stage[r] = draw(5);
                whole[r] = draw(2) ? 256 : draw(72);
                first[r] = draw(2) ? 256 : draw(72);
              }
              int part = draw(2) ? All : ((1 << i) | draw(512));
              int test = z.count(i, stage, first, whole, part, stationary);
              int check =
                  physical.brute(z, i, stage, first, whole, part, stationary);
              assert(test == check);
              transfers++;
            }
          }
    }
  cout << "support families " << families << " possible maxima " << supports
       << " independent transfers " << transfers << " partner cases "
       << partnerChecks() << "\n";
}
