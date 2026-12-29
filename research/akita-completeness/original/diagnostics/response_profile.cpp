#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <thread>
#include <vector>
using namespace std;
namespace {
using U = __uint128_t;
using Slot = array<int16_t, 128>;
using Row = array<Slot, 512>;
using Mask = array<array<int16_t, 31>, 6>;
U choose[129][32];
array<array<array<int16_t, 256>, 512>, 6> src;
int64_t risk[2][2977];
Mask draw(mt19937_64 &rng) {
  Mask m{};
  for (auto &a : m) {
    U rank = U(rng()) << 34;
    rank |= rng() >> 30;
    uint32_t signs = rng();
    U original = rank;
    int i = 128;
    for (int k = 31; k > 0; k--) {
      do {
        --i;
      } while (choose[i][k] > rank);
      rank -= choose[i][k];
      a[k - 1] = ((signs >> (k - 1)) & 1 ? -1 : 1) * (128 - i);
    }
    assert(!rank);
    for (int k = 0; k < 31; k++) {
      int pos = 128 - abs(a[k]);
      assert(!k || abs(a[k]) < abs(a[k - 1]));
      rank += choose[pos][k + 1];
    }
    assert(rank == original);
  }
  return m;
}
bool selected(const Mask &m, Row &out, int64_t cutoff) {
  int64_t r = 0;
  for (int j = 0; j < 512; j++) {
    Slot &cell = out[j];
    cell.fill(0);
    for (int h = 0; h < 6; h++) {
      const int16_t *p = src[h][j].data();
      for (int tap : m[h]) {
        const int16_t *v = p + abs(tap);
        if (tap > 0)
          for (int i = 0; i < 128; i++)
            cell[i] += v[i];
        else
          for (int i = 0; i < 128; i++)
            cell[i] -= v[i];
      }
    }
    auto t = risk[j < 80 || j >= 240];
    for (int v : cell)
      r += t[abs(v)];
    if (r > cutoff)
      return false;
  }
  return true;
}

constexpr int degree = 7;
constexpr int last = 529;
constexpr int width = 560;

constexpr int streams = 8;
constexpr int64_t scale = 1LL << 28;
using Hist = array<uint16_t, width>;
using Counts = array<uint32_t, width + 1>;
using Cost = array<double, degree + 1>;
using Coeff = array<int64_t, degree + 1>;
using Table = array<Hist, 65536>;
using Profile = array<int, last + 1>;
array<Table, streams> hist;
array<int, streams> sizes;
array<int, 512> fixedEnergy;
array<Coeff, 512> total;

Profile profile(Counts &c, int n) {
  partial_sum(c.begin(), c.end(), c.begin());
  assert(int(c.back()) == n);
  Profile h{};
  for (int s = 0; s < last; s++) {
    for (int t : {496, 529}) {
      int d = t - s;
      h[s] += d > 0 ? n - int(c[d]) : n + int(c[1 - d]);
      h[s] += n - int(c[min(width, t + s)]);
    }
  }
  h[last] = 4 * n;
  return h;
}
void check_profile() {
  for (int v = 0; v < width; v++) {
    Counts c{};
    c[v + 1] = 1;
    auto h = profile(c, 1);
    for (int s = 0; s < last; s++) {
      int z = 0;
      for (int r : {v, -v})
        for (int b : {s, -s})
          z += r + b < -528 || r + b > 495;
      assert(z == h[s]);
    }
  }
}

__int128_t lower(const Coeff &c, int s) {
  __int128_t v = 0;
  for (int k = degree; k >= 0; k--)
    v = (v * s * s >> 16) + c[k];
  return v;
}
struct Fit {
  Cost m{};
  array<Cost, last + 1> powers;
  array<double, last + 1> norm;
  explicit Fit(int e) {
    m[0] = 1;
    double p = .246;
    for (int k = 1; k <= degree; k++) {
      int d = 2 * k - 1;
      m[k] = d * m[k - 1];
      if (k >= 2)
        m[k] += d * (d - 1) * (d - 2) / 6. * (1 - 3 * p) / 256 * m[k - 2];
      m[k] *= p * e * 1.06 / 65536;
    }
    for (int s = 0; s <= last; s++) {
      double v = 1;
      for (int k = 0; k <= degree; k++) {
        powers[s][k] = v / m[k];
        v *= double(s * s) / 65536;
      }
      norm[s] = 1 / accumulate(powers[s].begin(), powers[s].end(), 0.);
    }
  }
  Coeff majorant(const Profile &h) const {
    array<Cost, degree + 1> inv{};
    Cost y{}, d{}, mass{};
    for (int i = 0; i <= degree; i++)
      inv[i][i] = mass[i] = 1;
    for (int round = 0; round < 70; round++) {
      double best = 1e-10;
      Cost enter{};
      for (int s = 0; s <= last; s++) {
        if (!h[s])
          continue;
        double v =
            h[s] - inner_product(y.begin(), y.end(), powers[s].begin(), 0.);
        if (v * norm[s] > best) {
          best = v * norm[s];
          enter = powers[s];
          for (auto &x : enter)
            x *= norm[s];
        }
      }
      for (int i = 0; i <= degree; i++) {
        if (-y[i] > best) {
          enter.fill(0);
          enter[i] = 1;
          best = -y[i];
        }
      }
      if (best == 1e-10)
        break;
      int row = -1;
      double step = 1e30;
      for (int i = 0; i <= degree; i++) {
        d[i] = inner_product(inv[i].begin(), inv[i].end(), enter.begin(), 0.);
        if (d[i] > 1e-12 && step > mass[i] / d[i]) {
          step = mass[i] / d[i];
          row = i;
        }
      }
      if (row < 0)
        break;
      for (auto &a : inv[row])
        a /= d[row];
      mass[row] = step;
      for (int i = 0; i <= degree; i++) {
        y[i] += best * inv[row][i];
        if (i == row)
          continue;
        mass[i] -= step * d[i];
        for (int k = 0; k <= degree; k++)
          inv[i][k] -= d[i] * inv[row][k];
      }
    }
    Coeff c{};
    for (int i = 0; i <= degree; i++) {
      double v = ceil(scale * max(0., y[i]) / m[i]);
      assert(isfinite(v) && v < (1LL << 51));
      c[i] = int64_t(v);
    }
    for (int s = 0; s <= last; s++) {
      auto v = lower(c, s);
      int64_t target = h[s] * scale;
      if (v < target)
        c[0] += target - int64_t(v);
    }
    for (int s = 0; s <= last; s++)
      assert(lower(c, s) >= h[s] * scale);
    return c;
  }
};
}

int main(int argc, char **argv) {
  assert(argc == 4);
  int seed = stoi(argv[1]);
  int logN = stoi(argv[2]);
  int eighths = stoi(argv[3]);
  assert((logN == 18 || logN == 20) && (eighths == 4 || eighths == 5));
  int samples = 1 << logN;
  int64_t cutoff = int64_t(eighths) << 33;
  check_profile();
  ifstream in("third.i8", ios::binary);

  for (int i = 0; i <= 128; i++) {
    choose[i][0] = 1;
    for (int j = 1; j <= min(31, i); j++)
      choose[i][j] = choose[i - 1][j - 1] + choose[i - 1][j];
  }
  for (auto &r : src)
    for (auto &c : r)
      for (int i = 0; i < 128; i++) {
        int v = int8_t(in.get());
        assert(in && abs(v) <= 16);
        c[i] = -v;
        c[i + 128] = v;
      }
  for (auto &a : risk)
    for (auto &v : a) {
      cin >> v;
      assert(0 <= v && v <= (1LL << 36));
    }
  assert(cin);

  for (int j = 0; j < 240; j++)
    for (int i = 0; i < 128; i++) {
      int v = int8_t(in.get());
      assert(in && abs(v) <= 16);
      fixedEnergy[j] += v * v;
    }
  for (int j = 80; j < 272; j++)
    fixedEnergy[j] += 224;
  vector<thread> th;
  for (int h = 0; h < streams; h++)
    th.emplace_back([h, seed, samples, cutoff]() {
      mt19937_64 rng(seed + h);
      Row out;
      for (int i = 0; i < samples / streams; i++) {
        auto m = draw(rng);
        if (!selected(m, out, cutoff))
          continue;
        sizes[h]++;
        for (int j = 0; j < 512; j++)
          for (int r = 0; r < 128; r++) {
            int s = abs(out[j][r]);
            assert(s < width);
            auto &count = hist[h][128 * j + r][s];
            assert(count < UINT16_MAX);
            count++;
          }
      }
    });
  for (auto &t : th)
    t.join();
  int n = accumulate(sizes.begin(), sizes.end(), 0);
  assert(0 < n && n <= samples);
  th.clear();
  for (int h = 0; h < streams; h++)
    th.emplace_back([h, n]() {
      for (int j = h; j < 512; j += streams) {
        Fit fit(fixedEnergy[j] + (j >= 80 && j < 240 ? 4 : 5) * 4816);
        for (int r = 0; r < 128; r++) {
          Counts c{};
          for (const auto &t : hist)
            for (int k = 0; k < width; k++)
              c[k + 1] += t[j * 128 + r][k];
          auto co = fit.majorant(profile(c, n));
          for (int k = 0; k <= degree; k++)
            total[j][k] += co[k];
        }
      }
    });
  for (auto &t : th)
    t.join();
  cout << n << endl;
  for (int j = 0; j < 512; j++) {
    cout << fixedEnergy[j];
    for (auto v : total[j])
      cout << " " << v;
    cout << "\n";
  }
}
