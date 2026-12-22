#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <vector>
using I = long long;
using Vec = std::array<int, 64>;
using Lines = std::vector<std::pair<I, I>>;
constexpr int R = 1024, C = 2560, S = 250, T = 321;
std::array<Vec, R + C> input{}, marks{};
std::array<int, R + C> gross{};
I lookup[2][2][64][4][T], lower[T];
int mode[R + C], diff[8][16];
Lines bound[4][4][2];
int main(int argc, char **argv) {
#ifdef NDEBUG
  return 4;
#endif
  assert(argc == 3);
  std::ifstream profile(argv[1]), cert(argv[2]);
  for (int j = 0; j < R + C; j++) {
    for (auto &u : input[j]) {
      profile >> u;
      gross[j] += u;
    }
    for (auto &w : marks[j])
      profile >> w;
    if (j >= R)
      profile >> mode[j];
  }
  assert(profile);
  int slope, b;
  cert >> slope >> b;
  for (auto &m : bound)
    for (auto &a : m)
      for (auto &row : a) {
        int n;
        cert >> n;
        row.resize(n);
        for (auto &[p, q] : row)
          cert >> p >> q;
      }
  assert(cert);
  std::ifstream shifts("shift.txt");
  for (auto &row : diff)
    for (auto &v : row)
      shifts >> v;
  assert(shifts);
  for (int i = 0; i < T; i++) {
    lower[i] = std::min<I>(5011091, 265454 + (I(i) * S * 6801 + 31) / 32);
    for (int j = 0; j < 512; j++) {
      int v = 171 * j % 512 / 16;
      int r = 171 * ((j + 511) % 512) % 512;
      int w = r / 16, h = (w - v + 43) % 32, g = (j >= 80) + (j >= 240) + (j >= 272);
      assert(h <= 1);
      for (int k = 0; k < 4; k++)
        for (int z = 0; z < 2; z++)
          for (int t = 0; t < 2; t++) {
            int x = std::max(0, i * S + (!z && t && w >= 14 && w < 22 ? diff[w - 14][r % 16] : 0));
            I cost = I(1) << 60;
            for (auto [p, q] : bound[k][g][int(v == 8)])
              cost = std::min(cost, p * x + q);
            lookup[t][z][2 * v + h][k][i] += cost;
          }
    }
  }
  I top = -(I(1) << 60), lp = 0;
  int rtop = 0, ctop = 0, rlo = 0, clo = 0;
  for (int i = 0; i < R; i++) {
    bool marked[64]{};
    int f = 152 + int(i / 128 >= 2);
    for (int t = f; t < f + 32; t++)
      marked[(3 * t) % 64] = true;
    for (int c = 0; c < C; c++) {
      int j = R + c;
      int U[64];
      I middle = 0, price = I(gross[i] + gross[j]) * 32 * b;
      for (int t = 0; t < 64; t++) {
        int a = (input[i][t] + input[j][t] + S - 1) / S;
        assert(0 <= a && a < T);
        U[t] = a;
        middle += 16LL * lower[a];
      }
      for (int t = 0; t < 32; t++) {
        int l = t + (marked[t] ? 0 : 32);
        int k = (marks[i][l] || marks[j][l]) + 2 * (marks[i][l ^ 32] || marks[j][l ^ 32]);
        for (int a = 0; a < 2; a++) {
          int w = (t + 21 + a) % 32;
          price +=
              lookup[mode[j]][0][2 * t + a][k][U[w]] + lookup[mode[j]][1][2 * t + a][k][U[w + 32]];
        }
      }
      if (price > top) {
        top = price;
        rtop = i;
        ctop = c;
      }
      if (middle > lp) {
        lp = middle;
        rlo = i;
        clo = c;
      }
    }
  }
  std::cout << argv[1] << " " << slope << " " << b << " " << top << " " << rtop << " " << ctop
            << " " << lp << " " << rlo << " " << clo << "\n";
}
