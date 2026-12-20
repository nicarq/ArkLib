#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <set>
#include <vector>

#ifdef NDEBUG
#error Assertions must be enabled
#endif

using Grid = std::array<int, 11>;
using Marks = std::array<int, 9>;
int counts[3]{};
std::set<Grid> grids[3];
int residue(int x) { return (x + 110) % 11; }
void inspect(Marks marks, int classes) {
  int rank = std::min(2, classes);
  if (!rank)
    return;
  int weight[10]{}, active = 0;
  for (int j : marks)
    if (j) {
      weight[j]++;
      active++;
    }
  if (active < 3)
    return;
  if (rank == 2 && active - *std::max_element(weight, weight + 10) < 3)
    return;
  counts[rank]++;
  for (int sign : {-1, 1}) {
    Grid cells{}, coverage{};
    cells.fill(-1);
    for (int i = 0; i < 9; ++i)
      cells[residue(3 * sign * i)] = marks[i];
    std::array<Grid, 11> selected{};
    for (int x = 0; x < 11; ++x) {
      int first = 0, second = 0;
      for (int age = 10; age >= 0; age--) {
        int t = residue(x - age), label = cells[t];
        if (label < 0)
          continue;
        bool enters = label && label != first && (!first || !second);
        if (enters) {
          if (!first)
            first = label;
          else
            second = label;
        } else {
          ++coverage[t];
          selected[t][age] = 1;
        }
      }
      assert(1 + int(second != 0) == rank);
    }
    Grid ends{};
    for (int t = 0; t < 11; ++t) {
      if (cells[t] < 0)
        continue;
      assert(coverage[t] >= 2);
      for (int age = 0; age <= 10; age++)
        assert(selected[t][age] == (age < coverage[t]));
      int j = (t + coverage[t]) % 11;
      assert(cells[j] >= 0);
      assert(!ends[j]);
      ends[j] = 1;
    }
    grids[rank].insert(coverage);
  }
}
void enumerate(int i, int groups, Marks m) {
  if (i == 9) {
    inspect(m, groups);
    return;
  }
  for (int j = 0; j <= groups + 1; ++j) {
    m[i] = j;
    enumerate(i + 1, std::max(j, groups), m);
  }
}
int deficit(const Grid &coverage, int start, int width, bool second) {
  constexpr int no = -999;
  std::array<int, 66> scores{};
  scores.fill(no);
  scores[0] = 0;
  for (int t = -10; t < width; t++) {
    int d = coverage[residue(start + t)];
    if (!d || (second && t < 0 && residue(start + t) != 0))
      continue;
    int x = std::max(0, t), y = std::clamp(t + d, 0, width);
    for (int k = std::min(width, x + 11); k >= 0; --k) {
      int end = std::max(k, y), cost = std::max(0, y - std::max(x, k));
      scores[end] = std::max(scores[end], scores[k] + 1 - cost);
    }
    if (x > 1) {
      scores[x] = std::max(
          scores[x], *std::max_element(scores.begin() + 1, scores.begin() + x));
      std::fill(scores.begin() + 1, scores.begin() + x, no);
    }
  }
  return std::max(std::max(0, scores[0] - 1),
                  *std::max_element(scores.begin() + 1, scores.end()));
}
int main() {
  enumerate(0, 0, {});
  for (int rank : {1, 2}) {
    for (auto &g : grids[rank]) {
      int missing = 0;
      for (int t = 0; t < 11; t++)
        if (!g[t]) {
          assert(deficit(g, residue(t - 1), 57, false) <= rank - 1);
          ++missing;
        }
      assert(missing == 2);
      for (int phase = 0; phase < 11; phase++) {
        int width = 57;
        while (g[residue(phase + width - 1)])
          ++width;
        assert(width <= 64);
        assert(deficit(g, phase, width, true) <= 0);
      }
    }
    std::cout << "rank " << rank << " patterns " << counts[rank] << " grids "
              << grids[rank].size() << "\n";
  }
}
