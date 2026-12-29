#include "physical.hpp"

int main() {
  FixedTape g;
  u.resize(5242880);
  for (auto &v : u)
    v = g.field();
  auto p1 = g.point(), p2 = g.point();
  Witness zero(0, {0}, Layout({0}, 110 * 256 * D), {});
  Words output;
  Packet x(D);
  x[1] = 1;
  vector<int> slots;
  for (int r = 0; r < 1024; ++r) {
    int slot = r < 640 ? r : 640 + 5 * (r - 640);
    slots.push_back(slot);
    zero.positions = {slot};
    fill(zero.response.begin(), zero.response.end(), 0);
    zero.accept({r * 315 % 1024, x, read_mask(64, 32)});
    append(output, zero.response);
  }
  zero.positions = slots;
  zero.response = std::move(output);
  zero.finish();
  auto &x1 = zero.layout.value;
  Witness one(1, numbers(256), Layout({0}, 3908608), p1);
  for (int i = 0; i < 110; ++i) {
    auto a = x1.begin() + i * 256 * D;
    one.accept({i, Packet(a, a + 256 * D), read_mask(128, 16)});
  }
  one.finish();
  auto &x2 = one.layout.value;
  x2.resize(30 * 1024 * 128);
  save("prefix.i8", x2);
  Witness two(2, numbers(1024), Layout({0}, 755712), p2);
  for (int i = 0; i < 30; ++i) {
    auto a = x2.begin() + i * 1024 * 128;
    two.accept({i, Packet(a, a + 1024 * 128), read_mask(128, 1)});
  }
  two.finish();
  save("third.i8", two.layout.value);
}
