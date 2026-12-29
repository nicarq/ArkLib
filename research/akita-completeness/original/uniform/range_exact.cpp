#include <algorithm>
#include <cassert>
#include <cstdlib>
#ifdef NDEBUG
#error Require assertions for integer bounds
#endif
#include <cstdint>
#include <cstdio>
#include <iterator>
using namespace std;
using S = long long;
using U = unsigned long long;
using Big = unsigned __int128;
using Signed = __int128;
constexpr int W = 31, L = 64 * W, H = 3800;
constexpr S F = S(1) << 49;
constexpr U P = U(1) << 60;
constexpr U denominator = 1773601735719173181ULL;
constexpr S maxSlope = S(1) << 38;
Big dp[W + 1][L + 65];
int8_t src[7][128][128];
S g[H + 2 * L + 1], out[H + 1];
U mass[L + 1];

int anchor(int norm, int scale) {
  int lo = 0, hi = L + 1;
  while (lo + 1 < hi) {
    int mid = (lo + hi) / 2;
    if (128LL * 1000000 * mid * mid <= 31LL * scale * scale * norm)
      lo = mid;
    else
      hi = mid;
  }
  return lo;
}

void addrow(const int8_t *s) {
  int norm = 0;
  for (auto &row : dp)
    fill(begin(row), end(row), Big(0));
  dp[0][0] = 1;
  for (int n = 1; n <= 128; n++) {
    int a = abs(int(s[n - 1]));
    assert(a <= 64);
    norm += a * a;
    for (int j = min(n, W); j >= max(1, W + n - 128); --j) {
      Big *p = dp[j - 1], *q = dp[j];
      for (int k = 0; k <= j * 64; k++) {
        Big sum = q[k] + p[abs(k - a)] + p[k + a];
        q[k] = sum >> (n >= 120);
      }
    }
  }
  int last = 0;
  U total = 0;
  for (int k = 0; k <= L; k++) {
    mass[k] = U((dp[W][k] * (k ? 2 : 1)) / denominator);
    assert(mass[k] <= P - total);
    total += mass[k];
    if (mass[k])
      last = k;
  }
  assert(P - total < 2100);
  int a = anchor(norm, 779), b = max(a + 1, anchor(norm, 1218));
  assert(0 <= a && a < b && b <= L);
  for (int j = 1; j <= H; j++) {
    const S *t = g + L + j;
    S fa = (t[-a] + t[a] + 1) / 2, fb = (t[-b] + t[b] + 1) / 2;
    S slope = clamp((fb - fa) / (b * b - a * a), -maxSlope, maxSlope);
    S off = fa - slope * a * a;
    Signed mean = Signed(128) * off + Signed(31) * norm * slope;
    if (mean <= 0)
      slope = off = mean = 0;
    Big raw = Big(P - total) * max({F, off, off + slope * L * L});
    for (int k = 0; k <= last; k++) {
      S v = (t[-k] + t[k] + 1) / 2;
      raw += Big(mass[k]) * U(max(v, off + slope * k * k));
    }
    Signed ceilRaw = Signed((raw + P - 1) >> 60);
    Signed bound = 2000 * 128 * ceilRaw - 577 * mean;
    assert(bound >= 0);
    out[j] = S(min(Signed(F / 2), (bound + 1423 * 128 - 1) / (1423 * 128)));
  }
  for (int j = 1; j <= H; j++)
    g[L + j] = out[j];
  fill(g + L + H + 1, end(g), out[H]);
}
int main(int ac, char **av) {
  for (int f = 1; f < ac; f++) {
    auto h = fopen(av[f], "rb");
    if (!h || fread(src, 1, sizeof src, h) != sizeof src || fgetc(h) != EOF ||
        ferror(h))
      return 2;
    fclose(h);
    S totals[6] = {};
    S energy = 0;
    for (int j = 0; j < 128; j++) {
      fill(begin(g), g + L + 1, F);
      fill(g + L + 1, end(g), 0);
      for (int i = 0; i < 7; i++) {
        for (auto a : src[i][j])
          energy += int(a) * a;
        addrow(src[i][j]);
      }
      for (int z = 0; z < 6; z++)
        for (int cutoff : {2016, 2081}) {
          int r = cutoff;
          while (r > 1 &&
                 (r - 1) * (r - 1) * (100 + 2 * z) >= 100 * cutoff * cutoff)
            --r;
          totals[z] += g[L + r];
        }
    }
    printf("%lld ", energy);
    for (auto t : totals)
      printf("%lld ", t);
    printf("%s\n", av[f]);
    fflush(stdout);
  }
}
