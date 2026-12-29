#include "balance_kernel.hpp"

namespace {
array<Int, 2> fixed_images(int j, int r, const Phase *f) {
  Int t = unit;
  for (int i = 6; i < 12; i++)
    t = multiply(t, suffix(witness[i][j], r, f));
  Int bare = t;
  for (int i = 0; i < 6; i++)
    bare = multiply(bare, suffix(witness[i][j], r, f));
  return {t, bare};
}
}

int main(int argc, char **argv) {
  assert(argc == 2);
  limit = atoi(argv[1]);
  assert(limit >= 4 && limit <= 8);
  read_witness();
  int h;
  while (cin >> h) {
    Phase f[33];
    for (auto &z : f) {
      cin >> z.a >> z.b;
      assert(cin && abs(z.a) <= unit && abs(z.b) <= unit);
    }
    run(f, h ? 512 : 1, fixed_images);
  }
}
