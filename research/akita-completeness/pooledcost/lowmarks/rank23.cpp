#include <array>
#include <cassert>
#include <iostream>

int rank(unsigned pattern) {
  unsigned pivots[16] = {};
  int n = 0;
  for (int u = 0; u < 8; u++) {
    unsigned v = (pattern >> u) & 65535u;
    while (v) {
      int i = __builtin_ctz(v);
      if (!pivots[i]) {
        pivots[i] = v;
        ++n;
        break;
      }
      v ^= pivots[i];
    }
  }
  return n;
}

int main() {
  std::array<int, 9> counts = {};
  for (unsigned x = 0; x < (1u << 23); x++)
    ++counts[rank(x)];
  std::cout << counts.front();
  for (unsigned i = 1; i < counts.size(); ++i)
    std::cout << ' ' << counts[i];
  std::cout << '\n';
  assert(counts[0] == 1);
}
