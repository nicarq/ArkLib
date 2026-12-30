#include "physical.hpp"

int main() {
  FixedTape g;
  u.resize(5242880);
  for (auto &v : u)
    v = g.field();
  auto p1 = g.point(), p2 = g.point();
  vector<int> slots(12);
  for (auto &s : slots)
    cin >> s;
  Packet x(slots.size() * D);
  for (auto &v : x) {
    int a;
    cin >> a;
    assert(cin && (a == 0 || a == 4 || a == 32));
    v = a;
  }
  Witness zero(0, slots, Layout({0}, 110 * 256 * D), {});
  zero.accept({6, x, read_mask(64, 32)});
  zero.finish();
  auto &x1 = zero.layout.value;
  Witness one(1, numbers(256), Layout({0}, 3908608), p1);
  for (int i = 0; i < 110; i++) {
    auto a = x1.begin() + i * 256 * D;
    auto m = read_mask(128, 16);
    if (any_of(a, a + 256 * D, [](int v) { return v != 0; }))
      one.accept({i, Packet(a, a + 256 * D), m});
  }
  one.finish();
  auto &x2 = one.layout.value;
  x2.resize(30 * 1024 * 128);
  save("prefix.i8", x2);
  Witness two(2, numbers(1024), Layout({0}, 755712), p2);
  for (int i = 0; i < 30; i++) {
    auto a = x2.begin() + i * 1024 * 128;
    two.accept({i, Packet(a, a + 1024 * 128), read_mask(128, 1)});
  }
  assert(cin);
  two.finish();
  save("third.i8", two.layout.value);
}
