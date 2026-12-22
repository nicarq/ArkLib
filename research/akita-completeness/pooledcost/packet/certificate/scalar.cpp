#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using I = int64_t;
using L = __int128;
constexpr I R = 100000000000000, CUT = 300000;
I use[128], C[256], F[128], hi[CUT + 1];
I up(L n, I d) { return n >= 0 ? (n + d - 1) / d : -((-n) / d); }
struct Packet {
  I a, b, v, r[128];
};
vector<Packet> base, solo;
void add(int a, int b, I v, I W) {
  I e = W * a * a + v * b * b;
  if (!e)
    return;
  Packet p{a, b, v, {}};
  for (int k = 2; k < 128; k++) {
    I sum = W * C[(a * k) & 255] + v * C[(b * k) & 255];
    I h = max(I(0), (W + v) * (R - 1) - abs(sum));
    p.r[k] = (L)5000000 * (use[k] ? W : 370) * h / ((L)e * R);
  }
  if (v == 0 && a > 8)
    solo.push_back(p);
  else
    base.push_back(p);
}
int main() {
#ifdef NDEBUG
  return 1;
#endif
  I W, w1, w2, w3, alpha, step, first, B;
  cin >> W >> w1 >> w2 >> w3 >> alpha >> step >> first >> B;
  for (auto &v : C)
    cin >> v;
  for (auto &v : use)
    cin >> v;
  assert(cin && W == 491 && 0 <= alpha && alpha < 1000000 && first > 7680 &&
         step > 0 && 0 < B && B <= R);
  hi[0] = R;
  for (int k = 1; k <= CUT; k++) {
    hi[k] = up((L)hi[k - 1] * B, R);
  }
  for (I x : {W, w1, w2, w3})
    for (int a = 0; a <= 16; a++)
      for (int b = a % 2; b <= 16 - a; b += 2)
        add(a, b, x, W);
  for (int a = 1; a <= 16; a++)
    add(a, 0, 0, W);
  solo.push_back({});
  int t;
  while (cin >> t) {
    for (auto &a : F)
      cin >> a;
    assert(F[1] < 0 && cin);
    I fee = 0;
    for (int k = 2; k < 128; k++) {
      assert(F[k] >= 0);
      fee += F[k];
    }
    assert(fee < 1000 * R);
    L error = 0;
    for (int k = 2; k < 128; k++)
      error += (L)F[k] * (use[k] ? 1000 * alpha + 2 : 1);
    I err = up(error, 1000000000);
    for (int T = first;; T += step) {
      I best = 0;
      array<I, 4> arg{};
      for (auto &p : base)
        for (auto &q : solo) {
          I v = q.a ? 7680 : 0;
          assert(T >= v);
          L z = 0;
          for (int k = 2; k < 128; k++) {
            I r = min(CUT, ((T - v) * p.r[k] + v * q.r[k]) / 1000000);
            z += (L)F[k] * hi[r] * (use[k] ? 1000000 - alpha : 1000000);
          }
          I price = (z + (L)R * 1000000 - 1) / ((L)R * 1000000);
          if (price > best) {
            best = price;
            arg = {p.a, p.b, p.v, q.a};
          }
        }
      I sum = F[0] + best + err;
      cout << t << " " << T << " " << sum;
      for (auto a : arg)
        cout << " " << a;
      cout << "\n";
      if (T >= 120000)
        break;
    }
  }
}
