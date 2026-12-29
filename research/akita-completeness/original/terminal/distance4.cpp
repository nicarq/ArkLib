#include <cassert>
#include <cstdint>
#include <cstdio>
using Word = __uint128_t;
int wt(Word x) {
  return __builtin_popcountll(x) + __builtin_popcountll(x >> 64);
}
Word rot(Word x, int j) { return j ? ((x << j) | (x >> (128 - j))) : x; }
Word mul(Word x, Word y) {
  Word a = 0;
  for (int i = 0; i < 128; i++)
    if ((x >> i) & 1)
      a ^= rot(y, i);
  return a;
}
Word inv(Word x) {
  Word z = 1, p = x;
  for (int i = 0; i < 7; i++) {
    z = mul(z, p);
    p = mul(p, p);
  }
  assert(mul(z, x) == 1);
  return z;
}
template <int d> bool check(Word *r, Word x, int i, int n, int lim) {
  if constexpr (d == 0)
    return wt(x) > lim;
  else {
    for (int k = i; k <= n - d + 1; ++k)
      if (!check<d - 1>(r, x ^ r[k], k + 1, n, lim))
        return false;
    return true;
  }
}
bool test(Word x) {
  Word r[128];
  for (int i = 0; i < 128; i++)
    r[i] = rot(x, i);
  return wt(x) > 11 && check<1>(r, x, 1, 64, 10) && check<2>(r, x, 1, 85, 9) &&
         check<3>(r, x, 1, 96, 8) && check<4>(r, x, 1, 102, 7) &&
         check<5>(r, x, 1, 106, 6);
}
int main(int argc, char **argv) {
  for (int i = 1; i < argc; i++) {
    FILE *f = fopen(argv[i], "rb");
    int raw[12][63];
    assert(fread(raw, 1, sizeof(raw), f) == sizeof(raw));
    fclose(f);
    printf("%s", argv[i]);
    for (int j = 6; j < 12; j++) {
      Word x = 0;
      assert(raw[j][0] == 31);
      for (int k = 0; k < 31; k++)
        x |= Word(1) << raw[j][2 * k + 1];
      assert(wt(x) == 31);
      printf(" %d", test(x) && test(inv(x)));
    }
    puts("");
    fflush(stdout);
  }
}
