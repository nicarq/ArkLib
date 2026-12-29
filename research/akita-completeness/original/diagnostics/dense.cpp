#include "physical.hpp"

void fix_reads(const Witness &w, set<int> &fixed) {
  for (const auto &part : w.td) {
    for (size_t i = 0; i < part.slots.size(); i++) {
      auto p = part.letters.begin() + i * 256;
      if (any_of(p, p + 256, [](int x) { return x != 0; })) {
        fixed.insert(2 * part.slots[i]);
        fixed.insert(2 * part.slots[i] + 1);
      }
    }
  }
  const auto &s = w.level;
  int bits = (s.slices * s.br + s.dr) * 256 * 32 + 8192;
  int tail = bits + (2 * 128 + 2 * 64) * s.n;
  int end = w.h ? 3908608 : 57546368;
  for (int i = end - tail; i < end; ++i)
    assert(w.layout.value.at(i) == 0);
}
int main() {
  int nr;
  cin >> nr;
  u = readv<uint32_t>("setup.bin");
  assert(u.size() == 5242880);
  vector<int> slots(nr), tags(nr);
  vector<Mask> ms;
  set<int> fixed;
  auto hold = [&](int s) {
    for (int j = 0; j < 16; ++j)
      fixed.insert(16 * s + j);
  };
  for (int i = 0; i < nr; i++) {
    cin >> tags[i] >> slots[i];
    hold(slots[i]);
    ms.push_back(read_mask(64, 32));
  }
  Witness zero(0, slots, Layout({0}, 110 * 256 * D), {});
  for (int i = 0; i < nr; i++) {
    Packet row(nr * D);
    row[i * D] = 1;
    zero.accept({tags[i], std::move(row), ms[i]});
  }
  zero.finish();
  fix_reads(zero, fixed);
  auto &x1 = zero.layout.value;
  save("first.i8", x1);
  Witness one(1, numbers(256), Layout({0}, 3908608), vector<E>(26));
  for (int i = 0; i < 110; i++) {
    auto start = x1.begin() + i * 256 * D;
    auto m = read_mask(128, 16);
    bool live = false;
    for (int j = 0; j < 256; j++) {
      auto p = start + j * D;
      if (any_of(p, p + D, [](int v) { return v != 0; })) {
        hold(j);
        live = true;
      }
    }
    if (live)
      one.accept({i, Packet(start, start + 256 * D), m});
  }
  one.finish();
  fix_reads(one, fixed);
  save("fixed.i32", vector<int>(fixed.begin(), fixed.end()));
  auto &x2 = one.layout.value;
  x2.resize(30 * 1024 * 128);
  save("prefix.i8", x2);
  save("ed.i8", one.ed.letters);
  save("es.i32", one.ed.slots);
  Witness two(2, numbers(1024), Layout({0}, 755712), vector<E>(26));
  for (int i = 0; i < 30; i++) {
    auto a = x2.begin() + i * 1024 * 128;
    two.accept({i, Packet(a, a + 1024 * 128), read_mask(128, 1)});
  }
  assert(cin);
  two.finish();
  save("third.i8", two.layout.value);
  save("images.i64", two.images);
  save("counts.i32", overflow_counts(two.layout.value));
}
