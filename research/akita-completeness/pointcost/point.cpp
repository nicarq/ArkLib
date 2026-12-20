#include "moving/points.hpp"
int main() {
  for (int flip : {0, 1}) {
    P root(2048), m0 = earlyInput(), m1(2048);
    fill_n(root.begin(), 32, 1);
    if (flip)
      m0[17 * 32] = -1;
    for (int i = 0; i < 31; i++)
      m1[i * 16] = 1;
    auto z0 = convolution(m0, root);
    P slots(2048 * 6);
    digits(slots, 0, z0, 8, 6, 2048);
    assert(equal(z0.begin(), z0.end(), slots.begin()));
    auto z1 = convolution(m1, z0);
    P s2(30 * 1024 * 128);
    digits(s2, 0, z1, 16, 3, 2048);
    s2 = pack(s2);
    Opening::Coins coins;
    for (int i = 0; i < 10; i++)
      coins.coords[85 + i][0] = (19 >> i) & 1;
    coins.coords[91] = {1, 0, 2, 0};
    P v = coins.tracePartials(s2), e(240 * 128);
    digits(e, 0, v, 16, 8, 128);
    e = pack(e);
    auto energy = inner_product(e.begin(), e.begin() + 128, e.begin(), Z(0));
    assert(energy == 12544);
    cout << flip << " energy " << energy << endl;
    P tape(480 * 128);
    tape[0] = 1;
    for (int ctrl : {0, 1}) {
      if (ctrl)
        coins.coords[91] = Opening::one;
      v = coins.tracePartials(s2);
      digits(e, 0, v, 16, 8, 128);
      P D = linear(tape, e, 240, 2), nb(64 * 128);
      negative(nb, 0, D);
      nb = pack(nb);
      auto binary = inner_product(nb.begin(), nb.end(), nb.begin(), Z(0));
      cout << ctrl << " D2 binary energy " << binary << endl;
      assert(binary == (ctrl ? 0 : 196));
      assert(binary <= 224);
    }
  }
}
