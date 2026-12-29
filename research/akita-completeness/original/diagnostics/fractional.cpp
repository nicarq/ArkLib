#include "balance_kernel.hpp"

int main(int argc, char **argv) {
  assert(argc == 2);
  limit = atoi(argv[1]);
  assert(limit >= 0 && limit <= 62);
  read_witness();
  int h;
  while (cin >> h) {
    Phase f[33];
    for (auto &z : f) {
      cin >> z.a >> z.b;
      assert(cin && abs(z.a) <= unit && abs(z.b) <= unit);
    }
    array<Int, 128> law;
    for (auto &x : law) {
      cin >> x;
      assert(cin && abs(x) <= unit);
    }
    run(f, h ? 512 : 1, [&](int j, int r, const Phase *phase) -> array<Int, 2> {
      Int t = unit;
      int n = (j >= 80 && j < 240) ? 4 : 5;
      for (int i = 0; i < n; i++)
        t = multiply(t, law[r]);
      Int bare = t;
      if (limit == 62) {
        for (int i = 0; i < 6; i++)
          bare = multiply(bare, suffix(witness[i][j], r, phase));
      }
      return {t, bare};
    });
  }
}
