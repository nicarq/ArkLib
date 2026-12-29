#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using I = long long;
using W = __int128_t;
using U = uint64_t;
using Dig = int8_t;
using E = array<I, 4>;
constexpr I Q = 4294967197LL;
I mod(W x) {
  I t = x % Q;
  return t < 0 ? t + Q : t;
}
template <class T> vector<T> readv(string n) {
  ifstream in(n, ios::binary | ios::ate);
  assert(in);
  size_t len = in.tellg();
  assert(len % sizeof(T) == 0);
  vector<T> v(len / sizeof(T));
  in.seekg(0);
  in.read((char *)v.data(), len);
  assert(in);
  return v;
}
E mul(E a, E b) {
  array<W, 4> x{};
  for (int i = 0; i < 4; i++)
    for (int j = 0; j < 4; j++) {
      W v = W(a[i]) * b[j];
      if (!i || !j) {
        x[i + j] += v;
        continue;
      }
      x[abs(i - j)] += v * (1 + (i == j));
      if (i + j < 4)
        x[i + j] += v;
      else if (i + j > 4)
        x[8 - i - j] -= v;
    }
  return {mod(x[0]), mod(x[1]), mod(x[2]), mod(x[3])};
}
E eq(const vector<E> &p, int off, int len, int j) {
  E a{1, 0, 0, 0};
  for (int i = 0; i < len; i++) {
    E b = p[off + i];
    if (!((j >> i) & 1)) {
      for (auto &x : b)
        x = -x;
      b[0]++;
    }
    a = mul(a, b);
  }
  return a;
}
I repr(I x, int b, int n) {
  I hi = 0;
  for (int j = 0; j < n; j++)
    hi = hi * b + b / 2 - 1;
  I y = mod(x);
  return y <= min(hi, Q / 2) ? y : y - Q;
}
I native(I i) {
  U a = i / 10240 * 2048 + i % 2048;
  U z = 1 + (a + 1) * 0x9e3779b97f4a7c15ULL;
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  z ^= z >> 31;
  I r = repr(z % Q, 128, 5);
  int k = i / 2048 % 5;
  for (int j = 0; j < k; j++)
    r = (r + 64) >> 7;
  return ((r + 64) & 127) - 64;
}
I checks = 0;
void test(string_view name, I a, I b, I i = 0) {
  if (a != b) {
    cerr << "mismatch " << name << " " << i << " got " << a << " expected " << b
         << endl;
    exit(1);
  }
  ++checks;
}
vector<I> dec(const Dig *x, int n, int b, int d, int planes) {
  vector<I> v(n);
  for (int i = 0; i < n; i++) {
    I o = i / d * d * planes + i % d, r = 0;
    for (int k = planes - 1; k >= 0; k--) {
      int t = x[o + k * d];
      assert(-b / 2 <= t && t < b / 2);
      r = r * b + t;
    }
    test("repr", repr(r, b, planes), r, i);
    v[i] = mod(r);
  }
  return v;
}
vector<I> neg(const Dig *x, int n) {
  vector<I> y(n);
  for (int i = 0; i < n; i++) {
    I a = 0;
    for (int k = 0; k < 32; k++) {
      I t = x[k * n + i];
      assert(t == 0 || t == -1);
      a += (-t) * (1LL << k);
    }
    assert(a < Q);
    y[i] = mod(-a);
  }
  return y;
}
vector<uint32_t> u;
template <class F> pair<I, I> dot(int d, int cols, int row, int i, F x) {
  W low = 0, hi = 0;
  for (int j = 0; j < cols; j++) {
    auto p = &u[(row * cols + j) * d];
    for (int k = 0; k <= i; k++)
      low += I(p[k]) * x(j * d + i - k);
    for (int k = i + 1; k < d; k++)
      hi += I(p[k]) * x(j * d + i + d - k);
  }
  return {mod(low - hi), mod(hi)};
}
struct L {
  int blocks, cols, d, c, rows, lg, b, n, z, slices, br, bc, dr, dc;
};
L lv[] = {{1024, 2560, 2048, 64, 1, 9, 8, 11, 6, 8, 1, 11264, 1, 11264},
          {110, 256, 2048, 128, 1, 8, 16, 8, 3, 4, 1, 1792, 1, 1760},
          {30, 1024, 128, 128, 10, 10, 16, 8, 3, 1, 2, 2400, 2, 240},
          {12, 512, 128, 128, 8, 9, 32, 7, 2, 1, 2, 672, 2, 84},
          {8, 256, 128, 128, 7, 8, 64, 6, 2, 1, 3, 336, 2, 48},
          {7, 128, 128, 128, 8, 7, 64, 6, 2, 1, 3, 336, 2, 42},
          {5, 128, 128, 128, 8, 7, 64, 6, 2, 1, 0, 0, 0, 0}};
int main(int argc, char **argv) {
  assert(argc == 2 &&
         (string(argv[1]) == "sparse" || string(argv[1]) == "random"));
  bool sparse = string(argv[1]) == "sparse";
  const string path = "runs/" + string(argv[1]) + "/";
  u = readv<uint32_t>(path + "tape.u32");
  assert(u.size() == 5242880);
  for (int h = 0; h <= 6; h++) {
    auto [nb, cols, d, c, rows, lg, b, n, zp, ns, br, bc, dr, dc] = lv[h];
    string tag = "L" + to_string(h), pre = path + tag;
    vector<Dig> x;
    if (h)
      x = readv<Dig>(pre + (h == 1 ? "_src_logical.i8" : "_src_committed.i8"));
    auto src = [&](I idx) -> I {
      return h == 0 ? native(idx) : (idx < x.size() ? x[idx] : 0);
    };
    auto mask = readv<int>((sparse ? pre : "cross/" + tag) + "_n0_mask");
    auto z = readv<int>(sparse ? pre + "_accepted_z.i32"
                               : "cross/" + tag + "_n0_z.i32");
    vector<vector<pair<int, int>>> m(nb);
    int pos = 0;
    for (auto &v : m) {
      int r = mask[pos++];
      for (int j = 0; j < r; j++) {
        int a = mask[pos++], b = mask[pos++];
        v.emplace_back(a, b);
      }
    }
    test("masklen", pos, mask.size());
    test("zlen", z.size(), cols * d);
    int ztested = 0;
    if (!sparse || h > 0)
      for (int a = 0; a < cols * d; a++) {
        if (h == 0 && a % 261971 != 0 && a != cols * d - 1)
          continue;
        I s = 0;
        int k = a % d;
        for (int j = 0; j < nb; j++)
          for (auto [p, v] : m[j])
            s += (k < p ? -v : v) *
                 src(I(j) * cols * d + a - p + (k < p ? d : 0));
        test("z", s, z[a], a);
        ztested++;
      }
    cout << tag << " z " << ztested << flush;
    if (h == 6) {
      cout << endl;
      continue;
    }
    vector<E> points;
    if (h == 0) {
      auto p = readv<uint32_t>(path + "point0.u32");
      assert(p.size() == (sparse ? 120 : 30));
      if (sparse)
        for (int i = 0; i < 30; i++)
          points.push_back(
              {p[i * 4], p[i * 4 + 1], p[i * 4 + 2], p[i * 4 + 3]});
      else
        for (auto a : p)
          points.push_back({a, 0, 0, 0});
    } else {
      points = readv<E>(path + "point" + to_string(x.size()) + ".u64");
      if (h >= 2) {
        assert(points[5] == E{} && points[6] == E{});
        points.erase(points.begin() + 5, points.begin() + 7);
      }
    }
    auto w = readv<Dig>(pre + "_built_witness.i8");
    auto logical =
        readv<Dig>(path + "L" + to_string(h + 1) + "_src_logical.i8");
    assert(w == logical);
    if (h >= 1) {
      auto packed =
          readv<Dig>(path + "L" + to_string(h + 1) + "_src_committed.i8");
      assert(w.size() == packed.size());
      int diffs = 0;
      for (int i = 0; i < w.size(); i++) {
        int off = i / 128 * 128 + 4 * (i % 16), j = i / 16 % 4;
        int val = !j ? w[off + i % 128 / 64 * 64]
                     : (i % 128 < 64 ? w[off + j] + w[off + 64 + 4 - j]
                                     : w[off + 64 + j] - w[off + 4 - j]);
        test("pack", val, packed[i], i);
        diffs += w[i] != packed[i];
      }
      assert(diffs > 100);
    }
    int od = h < 2 ? 256 : 128, en = h < 2 ? 4 * c : 128, tn = rows * d;
    int yoff = cols * d * zp, toff = yoff + en * nb * n,
        tail = toff + tn * nb * n;
    auto zd = dec(w.data(), z.size(), b, d, zp);
    for (int i = 0; i < z.size(); i++)
      test("zd", zd[i], mod(z[i]), i);
    auto ed = dec(&w[yoff], en * nb, b, od, n),
         td = dec(&w[toff], tn * nb, b, od, n);
    auto tt = readv<I>(pre + "_g0_t_field.u64");
    assert(tt == td);
    for (auto [suffix, offset] : vector<pair<string, int>>{
             {"_g0_e_hat_build.i8", yoff}, {"_g0_t_hat.i8", toff}}) {
      auto y = readv<Dig>(pre + suffix);
      test("size", y.size(), offset == yoff ? toff - yoff : tail - toff);
      assert(equal(y.begin(), y.end(), w.begin() + offset));
    }
    int nT = 0;
    if (!sparse || h > 0)
      for (int i = 0; i < nb * tn; i++) {
        if (h <= 2 &&
            i % (h == 0   ? 335011
                 : h == 1 ? 6343
                          : 619) !=
                0 &&
            i != nb * tn - 1)
          continue;
        if (h >= 3 && i % 41 && i != nb * tn - 1)
          continue;
        auto u0 = dot(d, cols, i % tn / d, i % d,
                      [&](int a) { return src(I(i / tn) * cols * d + a); });
        test("T", u0.first, td[i], i);
        ++nT;
      }
    cout << " T " << nT << flush;
    if (sparse && h == 0) {
      const vector<pair<int, I>> atoms{{0, 1},
                                       {1, Q - 1},
                                       {31, 64},
                                       {32, Q - 64},
                                       {1023, Q / 2},
                                       {2048, Q / 2 + 1},
                                       {123456789, 5},
                                       {1073741823, Q - 71},
                                       {327 * 1048576 + 417, 129},
                                       {1010 * 1048576 + 271828, 777}};
      vector<I> expectedZ(z.size()), expectedE(ed.size()), expectedT(td.size()),
          wrongShift(td.size()), wrongSign(z.size()), wrongPos(ed.size());
      for (auto [i, field] : atoms) {
        int block = i / 1048576, j = i / 2048 % 512, k = i % 2048;
        I a = repr(field, 128, 5);
        for (int plane = 0; plane < 5; plane++) {
          int digit = ((a + 64) & 127) - 64, col = (j * 5 + plane) * d;
          a = (a - digit) / 128;
          for (int l = 0; l < d; l++) {
            int index = block * d + (k + l) % d;
            I c = (k + l >= d ? -digit : digit);
            expectedT[index] += c * u[col + l];
            wrongShift[index] += c * u[(col + l + 1) % u.size()];
          }
          for (auto [p, v] : m[block]) {
            expectedZ[col + (k + p) % d] += digit * v * (k + p >= d ? -1 : 1);
            wrongSign[col + (k + p) % d] += digit * v;
          }
        }
        assert(!a);
        E pos = mul(eq(points, 11, 9, j), eq(points, 0, 5, k % 32));
        E other = mul(eq(points, 10, 9, j), eq(points, 0, 5, k % 32));
        for (int t = 0; t < 4; t++) {
          int index = block * 256 + t * 64 + k / 32;
          expectedE[index] = mod(expectedE[index] + W(pos[t]) * field);
          wrongPos[index] = mod(wrongPos[index] + W(other[t]) * field);
        }
      }
      int nShift = 0, nSign = 0, nPos = 0;
      for (int i = 0; i < z.size(); i++) {
        test("analytic z", z[i], expectedZ[i], i);
        nSign += z[i] != wrongSign[i];
      }
      for (int i = 0; i < td.size(); i++) {
        test("analytic T", td[i], mod(expectedT[i]), i);
        nShift += td[i] != mod(wrongShift[i]);
      }
      for (int i = 0; i < ed.size(); i++) {
        test("analytic E", ed[i], expectedE[i], i);
        nPos += ed[i] != wrongPos[i];
      }
      assert(nShift > 0 && nSign > 0 && nPos > 0);
      cout << " analytic z/T/E " << z.size() << "/" << td.size() << "/"
           << ed.size() << " wrong shift/sign/point " << nShift << "/" << nSign
           << "/" << nPos << flush;

    } else if (h < 2) {
      int parts = d / c, lo = h == 0 ? 5 : 4;
      vector<E> weights;
      for (int j = 0; j < cols; j++)
        for (int k = 0; k < parts; k++) {
          auto wt =
              mul(eq(points, 11, lg, h == 0 ? j / 5 : j), eq(points, 0, lo, k));
          for (auto &r : wt)
            r = mod(W(r) * (1LL << (h == 0 ? 7 * (j % 5) : 0)));
          weights.push_back(wt);
        }
      int count = 0;
      for (int block = 0; block < nb; block++)
        for (int i = 0; i < c; i++) {
          if (!h && block % 191 && block != nb - 1)
            continue;
          W sums[4] = {};
          for (int j = 0; j < cols; j++)
            for (int k = 0; k < parts; k++) {
              I val = src((I(block) * cols + j) * d + i * parts + k);
              for (int t = 0; t < 4; t++)
                sums[t] += val * weights[j * parts + k][t];
            }
          for (int t = 0; t < 4; t++) {
            test("early", mod(sums[t]), ed[(block * 4 + t) * c + i],
                 (block * 4 + t) * c + i);
            count++;
          }
        }
      cout << " E " << count << flush;
    } else {
      vector<E> wt;
      for (int j = 0; j < cols; j++)
        wt.push_back(eq(points, 5, lg, j));
      for (int i = 0; i < nb * d; i++) {
        W folded = 0;
        for (int j = 0; j < cols; j++)
          for (int k = 0; k < 128; k += 16) {
            I f = k == 0 ? wt[j][0]
                         : (k < 64 ? wt[j][k / 16]
                                   : (k == 64 ? 0 : -wt[j][8 - k / 16]));
            folded += f *
                      src((i / d * cols + j) * d + (i % d - k + 128) % 128) *
                      (i % d < k ? -1 : 1);
          }
        test("trace", mod(folded), ed[i], i);
      }
      cout << " E " << nb * d << flush;
    }
    if (h < 4) {
      const int by = ns * br * od, dy = dr * od;
      int at = tail;
      auto qrow = [&](int width, int dim) {
        auto q = dec(&w[at], width, b, dim, n);
        at += width * n;
        return q;
      };
      auto nrow = [&](int width) {
        auto q = neg(&w[at], width);
        at += width * 32;
        return q;
      };
      vector<I> qB, qD;
      if (h <= 1) {
        auto qE = qrow(en, en), qA = qrow(d, d);
        qB = qrow(by, od);
        qD = qrow(dy, od);
        int stride = d / c;
        for (int a = 0; a < en; a++) {
          W acc = 0;
          int k = a % c;
          for (int j = 0; j < nb; j++)
            for (auto [p, v] : m[j]) {
              int l = p / stride;
              if (k < l)
                acc += v * ed[j * en + a + c - l];
            }
          test("qE", mod(acc), qE[a], a);
        }
        vector<pair<int, int>> nz;
        if (sparse && !h)
          for (int i = 0; i < z.size(); i++)
            if (z[i])
              nz.push_back({i, z[i]});
        for (int a = 0; a < d; a++) {
          if (!sparse && !h && a % 97 && a != d - 1)
            continue;
          W acc = 0;
          for (int j = 0; j < nb; j++)
            for (auto [p, v] : m[j])
              if (a < p)
                acc += v * td[j * d + a + d - p];
          I hi = 0;
          if (h || !sparse)
            hi = dot(d, cols, 0, a, [&](int ix) { return I(z[ix]); }).second;
          else {
            W sum = 0;
            for (auto [ix, val] : nz)
              if (ix % d > a)
                sum += I(u[ix / d * d + d + a - ix % d]) * val;
            hi = mod(sum);
          }
          test("qA", mod(acc - hi), qA[a], a);
        }
      }
      auto y = nrow(by), dd = nrow(dy);
      for (int a = 0; a < by; a++) {
        if (!sparse && !h && a % 31 && a % od != od - 1)
          continue;
        int sl = a / (br * od), lo = sl * nb / ns, stop = (sl + 1) * nb / ns;
        auto [red, hi] = dot(od, bc, a / od % br, a % od, [&](int ix) -> I {
          return ix < (stop - lo) * tn * n ? w[toff + lo * tn * n + ix] : 0;
        });
        test("B", red, y[a], a);
        if (h < 2)
          test("qB", hi, qB[a], a);
      }
      for (int a = 0; a < dy; a++) {
        auto [red, hi] = dot(od, dc, a / od, a % od,
                             [&](int ix) { return I(w[yoff + ix]); });
        test("D", red, dd[a], a);
        if (h < 2)
          test("qD", hi, qD[a], a);
      }
      int fstart = at - (by + dy) * 32, hstart = at - dy * 32;
      for (int r = 128; r >= 64; r /= 2) {
        int fn = r == 128 ? by : 128, hn = r == 128 ? dy : 128;
        vector<I> fq, hq;
        if (h < 2) {
          fq = qrow(r, r);
          hq = qrow(r, r);
        }
        vector<I> fx, hx;
        if (r == 128) {
          int nxt = at;
          fx = nrow(r);
          hx = nrow(r);
          for (int a = 0; a < r; a++) {
            auto [fr, fh] = dot(r, fn * 32 / r, 0, a,
                                [&](int i) { return I(w[fstart + i]); });
            auto [hr, hh] = dot(r, hn * 32 / r, 0, a,
                                [&](int i) { return I(w[hstart + i]); });
            test("F0", fr, fx[a], a);
            test("H0", hr, hx[a], a);
            if (h < 2) {
              test("qF0", fh, fq[a], a);
              test("qH0", hh, hq[a], a);
            }
          }
          fstart = nxt;
          hstart = nxt + r * 32;
        } else if (h < 2) {
          for (int a = 0; a < r; a++) {
            auto [fr, fh] = dot(r, fn * 32 / r, 0, a,
                                [&](int i) { return I(w[fstart + i]); });
            auto [hr, hh] = dot(r, hn * 32 / r, 0, a,
                                [&](int i) { return I(w[hstart + i]); });
            test("qF1", fh, fq[a], a);
            test("qH1", hh, hq[a], a);
          }
        }
      }
      test("tailend", at, w.size());
    } else
      test("empty", tail, w.size());

    cout << " tail " << tail << "/" << w.size() << endl;
  }
  cout << "checks " << checks << endl;
}
