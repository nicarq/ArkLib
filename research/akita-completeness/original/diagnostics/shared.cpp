#include "physical.hpp"

int main() {
  int n, count;
  cin >> n >> count;
  vector<int> slots(n);
  for (auto &s : slots)
    cin >> s;
  FixedTape tape;
  u.resize(5242880);
  for (auto &x : u)
    x = tape.field();
  auto p1 = tape.point(), p2 = tape.point();
  for (int b : {35, 59, 70, 94, 105})
    fill_n(u.begin() + b * 11 * 2048, 11 * 2048, 0);
  ifstream adjust("adjust.dat", ios::binary);
  if (adjust) {
    uint32_t address, value;
    while (adjust.read(reinterpret_cast<char *>(&address), 4)) {
      adjust.read(reinterpret_cast<char *>(&value), 4);
      assert(adjust && value < Q);
      u.at(address) = value;
    }
    assert(adjust.eof() && !adjust.gcount());
  }
  save("setup.u32", u);
  Witness root(0, slots, Layout({0}, 110 * 256 * D), {});
  for (int b = 0; b < count; ++b) {
    int g, m, position, h, coeff;
    cin >> g >> m;
    Packet row(slots.size() * D);
    for (int j = 0; j < m; ++j) {
      cin >> position >> h >> coeff;
      row.at(position * D + h) = coeff;
      assert(abs(coeff) < 8 && slots[position] > 4);
    }
    root.accept({g, std::move(row), read_mask(64, 32)});
  }
  root.finish();
  auto &x1 = root.layout.value;
  save("first.i8", x1);
  Witness one(1, numbers(256), Layout({0}, 3908608), p1);
  for (int i = 0; i < 110; ++i) {
    auto a = x1.begin() + i * 256 * D;
    auto mask = read_mask(128, 16);
    if (any_of(a, a + 256 * D, [](int x) { return x != 0; }))
      one.accept({i, Packet(a, a + 256 * D), mask});
  }
  one.finish();
  auto &x2 = one.layout.value;
  x2.resize(30 * 1024 * 128);
  save("prefix.i8", x2);
  save("opening.i8", one.ed.letters);
  save("slots.i32", one.ed.slots);
  save("reads.i32",
       vector<int>(one.outsideOpening.begin(), one.outsideOpening.end()));
  Witness two(2, numbers(1024), Layout({0}, 755712), p2);
  for (int i = 0; i < 30; ++i) {
    auto a = x2.begin() + i * 1024 * 128;
    two.accept({i, Packet(a, a + 1024 * 128), read_mask(128, 1)});
  }
  two.finish();
  assert(cin);
  save("third.i8", two.layout.value);
  sample(two.layout.value);
  save("images.i64", two.images);
}
