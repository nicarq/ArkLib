#include "physical.hpp"
#include <map>

int main() {
  FixedTape tape;
  for (int i = 0; i < 2753; ++i)
    tape.field();
  u.resize(5242880);
  for (auto &v : u)
    v = tape.field();
  auto p1 = tape.point(), p2 = tape.point();
  vector<int> slots(1024);
  for (auto &v : slots) {
    cin >> v;
    assert(cin && 0 <= v && v < 2560);
  }
  set<int> usedSlots(slots.begin(), slots.end());
  vector<int> positions(usedSlots.begin(), usedSlots.end());
  map<int, int> offset;
  for (size_t j = 0; j < positions.size(); ++j)
    offset[positions[j]] = j * D;
  Witness root(0, {0}, Layout({0}, 110 * 256 * D), {});
  Packet x(D);
  x[1] = 1;
  Words response(positions.size() * D);
  for (int r = 0; r < 1024; ++r) {
    root.positions = {slots[r]};
    fill(root.response.begin(), root.response.end(), 0);
    root.accept({315 * r % 1024, x, read_mask(64, 32)});
    int start = offset.at(slots[r]);
    for (int j = 0; j < D; ++j)
      response[start + j] += root.response[j];
  }
  root.positions = positions;
  root.response = std::move(response);
  root.finish();
  auto &x1 = root.layout.value;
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
  for (int i = 0; i < 30; ++i) {
    auto a = x2.begin() + i * 1024 * 128;
    two.accept({i, Packet(a, a + 1024 * 128), read_mask(128, 1)});
  }
  assert(cin);
  two.finish();
  save("third.i8", two.layout.value);
}
