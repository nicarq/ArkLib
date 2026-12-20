#include <cassert>
#include <cstdint>
#include <cstdio>
using Count = unsigned __int128;
int binom[18][18];
void show(Count x) {
  if (x > 9)
    show(x / 10);
  putchar('0' + int(x % 10));
}
template <int D> void run() {
  static_assert(D == 4 || D == 5);
  constexpr int length = 1 << (D - 1);
  for (int i = 0; i < 18; i++) {
    binom[i][0] = 1;
    for (int j = 1; j <= i; j++)
      binom[i][j] = binom[i - 1][j] + binom[i - 1][j - 1];
  }
  Count acc[7] = {};
  uint64_t seen = 0;
  for (int a = 0; a <= 128; a++)
    for (int b = a; b <= 128; b++)
      for (int c = b; c <= 128; c++)
        for (int d = c; d <= (D == 5 ? 128 : c); d++) {
          int weights[4] = {a, b, c, d};
          int weight = 1;
          for (int i = 0; i < D - 1;) {
            int j = i + 1;
            while (j < D - 1 && weights[j] == weights[i])
              j++;
            weight *= binom[D - 1 - i][j - i];
            i = j;
          }
          for (int j = 0; j < D - 1; j++)
            if (weights[j] && weights[j] != 128)
              weight *= 2;
          seen += weight;
          int v[16] = {};
          for (int i = 0; i < D - 1; i++)
            for (int j = 0; j < 1 << i; j++)
              v[j + (1 << i)] = (v[j] + weights[i]) & 255;
          int events[length];
          int w = 0, z = 0;
          int16_t low[16] = {};
          for (int i = 0; i < length; i++) {
            int sg = __builtin_parity(i) ? -1 : 1;
            events[i] = ((255 - v[i]) << 1) + (sg < 0);
            w += sg * v[i];
            z += sg * (v[i] & 15);
            low[15 - (v[i] & 15)] -= sg;
          }
          assert(w % 256 == 0 && z % 16 == 0);
          w = w / 256 + 8;
          z = z / 16 + 8;
          int hist[6][17] = {}, grid[17][17] = {};
          int16_t blocks[16] = {};
          for (int i = 0; i < 16; i++) {
            blocks[i] = z;
            z += low[i];
          }
          int plus[261] = {}, minus[261] = {};
          for (int event : events) {
            int pos = (event >> 1);
            if (pos < 5)
              ((event & 1) ? minus : plus)[pos + 256]++;
            ((event & 1) ? minus : plus)[pos]++;
          }
          for (int x = 0; x < 256; x++) {
            hist[0][w]++;
            grid[w][blocks[x & 15]]++;
            int u = 0, t = 0;
            for (int h = 1; h <= 5; h++) {
              u += plus[x + h - 1];
              t += minus[x + h - 1];
              for (int j = 0; j <= u + t; j++)
                hist[h][w + t - j] += binom[u + t][j];
            }
            w += minus[x] - plus[x];
          }
          for (int h = 0; h <= 5; h++)
            for (int j = 0; j <= 16; j++)
              acc[h] += Count(weight) * hist[h][j] * hist[h][j];
          for (int h = 0; h <= 16; h++)
            for (int j = 0; j <= 16; j++)
              acc[6] += Count(weight) * grid[h][j] * grid[h][j];
        }
  assert(seen == (1ULL << (8 * (D - 1))));
  for (int i = 0; i < 7; i++) {
    printf("%d %d ", D, i);
    show(acc[i]);
    putchar('\n');
  }
}

int main() {
  run<4>();
  run<5>();
}
