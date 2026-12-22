#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
using U = std::uint64_t;
using V = __uint128_t;
constexpr U base = U(1) << 44;
inline U product(U a, U b) { return U((V(a) * b + base - 1) >> 44); }
struct Values {
  V sum = 0;
  std::array<V, 4> omitted{};
};
int main() {
  int n, d, cut;
  while (std::cin >> n >> d >> cut) {
    assert(cut <= 15 && d >= 1 && d <= 6);
    std::array<U, 128> w, psi;
    for (auto &x : w)
      std::cin >> x;
    for (auto &x : psi)
      std::cin >> x;
    U residual = 0;
    for (int t = cut + 1; t < 128 - cut; t++)
      residual += w[t];
    for (int run = 0; run < n; ++run) {
      std::array<int, 4> a;
      for (auto &x : a)
        std::cin >> x;
      Values e, o;
      for (int i = -cut; i <= cut; i++)
        for (int j = -cut; j <= cut; j++)
          for (int k = -cut; k <= cut; k++)
            for (int l = -cut; l <= cut; l++) {
              U p = w[i & 127], q = w[j & 127], r = w[k & 127], s = w[l & 127];
              U z = product(product(p, q), product(r, s));
              if (!z)
                continue;
              int t = a[0] * i + a[1] * j + a[2] * k + a[3] * l;
              int u = a[1] * i + a[2] * j + a[3] * k - a[0] * l;
              int v = a[2] * i + a[3] * j - a[0] * k - a[1] * l;
              int h = a[3] * i - a[0] * j - a[1] * k - a[2] * l;
              U f = product(product(psi[t & 127], psi[v & 127]),
                            product(psi[(u + h) & 127], psi[(u - h) & 127]));
              U g = product(product(psi[(t + h) & 127], psi[(t - h) & 127]),
                            product(psi[(u + v) & 127], psi[(u - v) & 127]));
              e.sum += V(f) * z;
              o.sum += V(g) * z;
              auto add = [&](int idx, U x) {
                e.omitted[idx] += V(f) * x;
                o.omitted[idx] += V(g) * x;
              };
              if (i == 0)
                add(0, product(q, product(r, s)));
              if (j == 0)
                add(1, product(p, product(r, s)));
              if (k == 0)
                add(2, product(s, product(p, q)));
              if (l == 0)
                add(3, product(r, product(p, q)));
            }
      for (auto &v : {e, o}) {
        auto roundup = [](V x) { return U((x + base - 1) >> 44); };
        std::cout << std::min(base, roundup(v.sum) + 4 * residual) << " "
                  << std::min(base, roundup(*std::max_element(
                                        v.omitted.begin(), v.omitted.end())) +
                                        3 * residual)
                  << " ";
      }
      std::cout << "\n";
    }
  }
}
