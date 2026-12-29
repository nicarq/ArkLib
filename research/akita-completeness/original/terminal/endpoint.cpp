#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>

using I = int64_t;
using U = uint64_t;
constexpr I p = 4294967197;
struct K {
  I a, b, c, d;
  bool any() const { return a || b || c || d; }
};
I pos(I x) {
  x %= p;
  return x < 0 ? x + p : x;
}
I reduce(__int128 x) {
  x += (__int128)128 * p * p;
  U h = x >> 64;
  U m = U(x) >> 32;
  U l = uint32_t(x);
  return (l + 99 * m + 9801 * h) % p;
}
K operator*(const K &a, const K &b) {
  using L = __int128;
  L x0 = L(a.a) * b.a, x1 = L(a.a) * b.b + L(a.b) * b.a;
  L x2 = L(a.a) * b.c + L(a.b) * b.b + L(a.c) * b.a;
  L x3 = L(a.a) * b.d + L(a.b) * b.c + L(a.c) * b.b + L(a.d) * b.a;
  L x4 = L(a.b) * b.d + L(a.c) * b.c + L(a.d) * b.b;
  L x5 = L(a.c) * b.d + L(a.d) * b.c;
  L x6 = L(a.d) * b.d;
  return {reduce(x0 - 2 * x4 - 8 * x6), reduce(x1 - 2 * x5),
          reduce(x2 + 4 * x4 + 14 * x6), reduce(x3 + 4 * x5)};
}
K operator-(K a, K b) {
  return {pos(a.a - b.a), pos(a.b - b.b), pos(a.c - b.c), pos(a.d - b.d)};
}
K inv(K a) {
  K b{1, 0, 0, 0};
  auto n = (__uint128_t)p * p * p * p - 2;
  K f = a;
  for (; n; n >>= 1, f = f * f)
    if (n & 1)
      b = b * f;
  assert(!(a * b - K{1, 0, 0, 0}).any());
  return b;
}
void test(const char *path, int level) {
  int n = 1 << (12 - level), d = level == 3 ? 192 : 128;
  FILE *f = fopen(path, "rb");
  assert(f);
  std::vector<int8_t> data(4 * d * n);
  assert(fread(data.data(), 1, data.size(), f) == data.size());
  fclose(f);
  auto get = [&](int j, int t) {
    auto v = data.data() + 128 * ((t / 32) * n + j);
    int k = t % 16, h = t % 32 >= 16;
    I a = v[k + h * 64];
    auto part = [&](int l) {
      int x = k + 16 * (h ? 4 - l : l);
      assert((v[x] - v[128 + 2 * k - x]) % 2 == 0);
      return (v[x] + (h ? 1 : -1) * v[128 + 2 * k - x]) / 2;
    };
    I b = part(1), c = part(2), e = part(3);
    return K{pos(a - 2 * c), pos(b - 3 * e), pos(c), pos(e)};
  };
  int m = std::min(n - 1, d);
  std::vector<std::vector<K>> a(m, std::vector<K>(d));
  for (int j = 0; j < m; j++)
    for (int t = 0; t < d; t++)
      a[j][t] = get(j + 1, t) - get(0, t);
  for (int i = 0; i < m; i++) {
    int j = i;
    while (j < m && !a[j][i].any())
      j++;
    assert(j < m);
    std::swap(a[i], a[j]);
    K y = inv(a[i][i]);
    for (int k = i; k < d; k++)
      a[i][k] = a[i][k] * y;
    for (int l = i + 1; l < m; l++) {
      K z = a[l][i];
      for (int k = i; k < d; k++)
        a[l][k] = a[l][k] - z * a[i][k];
    }
  }
  int nz = 0;
  if (m < d) {
    assert(m == d - 1);
    std::vector<K> x(d);
    x[m] = K{1, 0, 0, 0};
    for (int i = m - 1; i >= 0; i--)
      for (int k = i + 1; k < d; k++)
        x[i] = x[i] - a[i][k] * x[k];
    for (int i = 0; i < d; i++)
      nz += x[i].any();
    assert(nz > 24);
    for (int j = 1; j < n; j++) {
      K z{};
      for (int i = 0; i < d; i++)
        z = z - (get(j, i) - get(0, i)) * x[i];
      assert(!z.any());
    }
  }
  printf("%d %d %d %s\n", level, m, nz, path);
  fflush(stdout);
}
int main(int ac, char **av) {
  for (int i = 2; i < ac; i++)
    test(av[i], atoi(av[1]));
}
