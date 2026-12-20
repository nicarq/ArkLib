#include "shapes.hpp"

struct PieceCheck {
  int i, offset, size, edge, cost;
};
using Label = vector<PieceCheck>;
struct DirectLayout {
  vector<Label> labels;
  vector<Label> paying;
  int o;
  explicit DirectLayout(const Graph &g) : o(g.outside) {
    int origin = (g.block * 8 - 124) * 256;
    for (int label = 0; label < 1024; label++) {
      map<int, vector<int>> loc;
      for (int t = 0; t < 11; t++) {
        int address =
            6 * 2560 + 1024 * 256 * 11 / 2048 + 11 * label + t - origin;
        if (address >= 0 && address < 2304)
          loc[address / 256].push_back(address % 256);
      }
      if (loc.empty())
        continue;
      Label all, exterior;
      bool possible = true;
      for (auto &[i, columns] : loc) {
        vector<int> outside;
        for (int j : columns)
          if (j / 64 != g.band)
            outside.push_back(j);
        int cost = outside.size(), k = -1;
        if (cost > o) {
          possible = false;
          break;
        }
        if (cost) {
          if (outside.front() == 0)
            k = 0;
          else if (outside.back() == g.band * 64 - 1)
            k = 1;
          else if (outside.front() == g.band * 64 + 64)
            k = 2;
          else if (outside.back() == 255)
            k = 3;
          assert(k >= 0);
          assert(cost == outside.back() - outside.front() + 1);
        }
        int neighbor = 0;
        for (auto &[n, v] : loc)
          if (n != i)
            neighbor = n - i;
        PieceCheck p{i, neighbor, int(columns.size()), k, cost};
        all.push_back(p);
        if (cost)
          exterior.push_back(p);
      }
      if (!possible)
        continue;
      labels.push_back(all);
      if (!exterior.empty())
        paying.push_back(exterior);
    }
  }
  bool closure(Width bound, Shape &out) const {
    vector<bool> live(paying.size(), true);
    for (size_t k = 0; k < paying.size(); k++) {
      for (auto c : paying[k])
        if (c.cost > bound[c.edge])
          live[k] = false;
    }
    for (;;) {
      Profile allowed{};
      Width peak{};
      for (size_t k = 0; k < paying.size(); k++)
        if (live[k]) {
          for (auto v : paying[k]) {
            assert(!allowed[v.i][v.edge]);
            allowed[v.i][v.edge] = v.cost;
            peak[v.edge] = max(peak[v.edge], v.cost);
          }
        }
      if (peak != bound)
        return false;
      Nine penalty{};
      for (int i = 0; i < 9; i++)
        for (int e = 0; e < 4; e++)
          penalty[i] = max(penalty[i], bound[e] - allowed[i][e]);
      bool changed = false;
      for (size_t k = 0; k < paying.size(); k++)
        if (live[k]) {
          for (auto v : paying[k])
            if (v.cost + penalty[v.i] > o) {
              live[k] = false;
              changed = true;
            }
        }
      if (!changed) {
        out = Shape{allowed, penalty, bound};
        return true;
      }
    }
  }
};
struct DirectCell {
  struct Choice {
    int l, z, r, count;
  };
  vector<Choice> options;
  DirectCell(const DirectLayout &d, const Shape &s, int i) {
    vector<PieceCheck> border;
    vector<int> cost{0};
    for (auto &label : d.labels) {
      bool usable = true;
      for (auto &part : label)
        if (part.cost && part.cost > s.width[part.i][part.edge])
          usable = false;
      if (!usable)
        continue;
      for (auto p : label)
        if (p.i == i) {
          if (p.size == 11) {
            cost.push_back(9999);
            for (int k = cost.size() - 1; k > 0; k--)
              cost[k] = min(cost[k], cost[k - 1] + p.cost);
          } else
            border.push_back(p);
        }
    }
    for (int take = 0; take < (1 << border.size()); take++) {
      int allowance = d.o - s.loss[i];
      array<int, 3> sizes{};
      for (size_t k = 0; k < border.size(); k++)
        if ((take >> k) & 1) {
          auto v = border[k];
          sizes[v.offset + 1] = v.size;
          allowance -= v.cost;
        }
      int n = -1;
      for (size_t k = 0; k < cost.size(); k++)
        if (cost[k] <= allowance)
          n = k;
      if (n >= 0)
        options.push_back({sizes[0], sizes[1], sizes[2], n});
    }
  }
  array<int, 4> table(int first, int whole, int held) const {
    array<int, 4> values{-500, -500, -500, -500};
    for (auto [l, z, r, n] : options) {
      int cap = min(whole - l - r,
                    first - ((held & 1) ? 0 : l) - ((held & 2) ? 0 : r)) -
                z;
      if (cap >= 0) {
        int p = 2 * bool(l) + bool(r);
        values[p] = max(values[p], min(n, cap / 11) + bool(z) + bool(r));
      }
    }
    return values;
  }
};
int main() {
  uint64_t generated = 0, survived = 0, entries = 0, reversed = 0;
  for (int b = 24; b <= 28; b++)
    for (int band = 0; band < 4; band++)
      for (int o = 0; o < 11; o++) {
        Graph g(511, b, band);
        g.prepare(o);
        DirectLayout d(g);
        Shapes modes(g);
        set<Width> candidates;
        for (int a = 0; a <= o; a++)
          for (int f = 0; f <= o; f++)
            for (int c = 0; c <= o; c++)
              for (int h = 0; h <= o; h++) {
                Shape check{};
                if (!d.closure({a, f, c, h}, check))
                  continue;
                generated++;
                bool larger = false;
                for (auto &s : modes.choices) {
                  bool fit = true;
                  for (int i = 0; i < 9; i++) {
                    if (s.loss[i] > check.loss[i])
                      fit = false;
                    for (int j = 0; j < 4; j++)
                      if (s.width[i][j] < check.width[i][j])
                        fit = false;
                  }
                  if (fit) {
                    larger = true;
                    break;
                  }
                }
                assert(larger);
                candidates.insert(check.maxima);
              }
        for (auto &s : modes.choices) {
          survived++;
          Shape independent{};
          assert(candidates.count(s.maxima));
          assert(d.closure(s.maxima, independent) &&
                 s.loss == independent.loss && s.width == independent.width);
          Graph copy = g;
          modes.create(s, copy);
          vector<DirectCell> rows;
          for (int i = 0; i < 9; i++) {
            rows.emplace_back(d, s, i);
            for (int held = 0; held < 4; held++)
              for (int cap = 0; cap <= g.H; cap++) {
                auto m = copy.transfer[i][held][cap];
                array<int, 4> ref{m.a, m.b, m.c, m.d};
                assert(rows.back().table(cap, 256, held) == ref);
                entries += 4;
              }
          }
          for (size_t k = 0; k < 32; k++) {
            Costs charges(g.H);
            for (int i = 0; i < 9; i++) {
              charges.first[i] = (11 * i + 53 * k + band) % (g.H + 1);
              charges.whole[i] = (13 * i + 29 * k + b) % (g.H + 1);
              charges.stage[i] = (k * (i + 1) + i * i + b) % 6;
            }
            int suffix[2] = {0, -500};
            for (int i = 8; i >= 0; i--) {
              int held = (i > 0 && charges.stage[i - 1] < charges.stage[i]) +
                         2 * (i < 8 && charges.stage[i + 1] < charges.stage[i]);
              auto c = rows[i].table(charges.first[i], charges.whole[i], held);
              int left[2] = {max(c[0] + suffix[0], c[1] + suffix[1]),
                             max(c[2] + suffix[0], c[3] + suffix[1])};
              suffix[0] = left[0];
              suffix[1] = left[1];
            }
            assert(charges.upper(copy) >= suffix[0]);
            reversed++;
          }
        }
      }
  cout << "valid physical length bounds " << generated << ", retained "
       << survived << ", transfer entries " << entries
       << ", reverse upper checks " << reversed << endl;
}
