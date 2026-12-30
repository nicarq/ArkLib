#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using Count = __uint128_t;

static void print_count(Count n) {
  if (n >= 10)
    print_count(n / 10);
  std::cout << int(n % 10);
}

static void accumulate_count(Count &total, Count added) {
  total += added;
  assert(total >= added);
}

struct Histogram {
  std::vector<Count> values;
  int first = 1, last = 0;
  bool empty() const { return first > last; }

  void clear() {
    if (!empty())
      std::fill(values.begin() + first, values.begin() + last + 1, 0);
    first = 1;
    last = 0;
  }

  void reserve_range(int size, int lower, int upper) {
    if (values.empty())
      values.resize(size);
    if (empty()) {
      first = lower;
      last = upper;
    } else {
      first = std::min(first, lower);
      last = std::max(last, upper);
    }
  }

  void translate(int size, const Histogram &source, int shift) {
    int lower = source.first + shift;
    int upper = std::min(size - 1, source.last + shift);
    if (lower > upper)
      return;
    reserve_range(size, lower, upper);
    for (int i = lower; i <= upper; ++i)
      accumulate_count(values[i], source.values[i - shift]);
  }
};

static int index_for(int taps, int residue, bool below) {
  return (2 * taps + below) * 32 + (residue + 32) % 32;
}

int main() {
  int width, weight, size;
  std::cin >> width >> weight >> size;
  assert(std::cin && 1 <= width && width <= 128 && 1 <= weight && weight <= 31);
  assert((weight & 1) && 1 <= size && size <= 14337);
  std::vector<int> last_support(width);
  for (auto &site : last_support) {
    std::cin >> site;
    assert(std::cin && (site == 0 || site == 1));
  }
  std::vector<Histogram> current((weight + 1) * 64), next(current.size());
  for (int start = 0; start < 16; ++start) {
    for (auto &state : current)
      state.clear();
    auto &initial = current[index_for(0, start, false)];
    initial.reserve_range(size, 0, 0);
    initial.values[0] = 1;
    for (int i = width - 1; i >= 0; --i) {
      for (auto &state : next)
        state.clear();
      for (int k = 0; k <= weight; ++k) {
        for (bool below : {false, true}) {
          for (int u = 0; u < 32; ++u) {
            const auto &source = current[index_for(k, u, below)];
            if (source.empty())
              continue;
            int digit = (u + 8) % 16 - 8;
            int energy = digit * digit * (1 + (i % 4 != 0));
            if (k + i >= weight)
              next[index_for(k, u, below || last_support[i])].translate(
                  size, source, energy);
            if (k < weight && (below || last_support[i])) {
              for (int sign : {-1, 1})
                next[index_for(k + 1, u + sign, below)].translate(size, source,
                                                                  energy);
            }
          }
        }
      }
      current.swap(next);
    }
    Count count = 0;
    for (bool below : {false, true})
      for (auto n : current[index_for(weight, 1 - start, below)].values)
        accumulate_count(count, n);
    print_count(count);
    std::cout << '\n';
  }
}
