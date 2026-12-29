#include "physical.hpp"

bool live(const Packet &x, int row, int col, int count) {
  int off = (row * 1024 + col) * 128;
  return any_of(x.begin() + off, x.begin() + off + 128 * count,
                [](int v) { return v != 0; });
}

void check_low(const Packet &x, int high_col) {
  for (int i : {2, 3, 10}) {
    for (int t = 0; t < 30; ++t) {
      for (int r = 0; r < 128; ++r) {
        int a = x[(1024 * t + i) * 128 + r],
            b = x[(1024 * t + 512 + i) * 128 + r];
        assert(t == 6 ? abs(a) == 8 : a == 0);
        assert(t == 1 ? abs(b) == 8 : b == 0);
      }
    }
    for (int c : {high_col, 138}) {
      int offset = (3 * c + 2) * 16 + i;
      assert(!live(x, offset / 1024, offset % 1024, 1));
    }
  }
}

static void check_pivots_at(const Packet &x, const set<int> &previous,
                            int bit_pos) {
  vector<pair<int, int>> schedule{{16, 20}, {22, 20}, {3, 12},
                                  {9, 36},  {10, 14}, {29, bit_pos}};
  set<int> seen;
  vector<pair<int, int>> earlier;

  for (auto [t, pos] : schedule) {
    int c = 16 * pos;
    int k = 0;
    while (k < 16 && !live(x, t, c + k, 1))
      ++k;
    assert(k < 16 && (t != 29 || k < 2));
    int base = (1024 * t + c + k) * 128;
    I pair = 0;
    for (int i = 0; i < 64; ++i)
      pair += x[base + i] * x[base + i] + x[base + i + 64] * x[base + i + 64];
    assert(pair > 0 && pair < Q);
    for (int d = 0; d < 10; ++d) {
      int image = 10 * t + d;
      int tile = (3312 + 8 * image) % 512;
      if (tile != 0 && tile != 8 && tile != 24)
        continue;
      int slot = 64 * d + pos;
      assert(!previous.count(slot) && !seen.count(slot));
      seen.insert(slot);
      for (auto [prior, row] : earlier)
        if (row == d)
          assert(!live(x, prior, c, 16));
      earlier.emplace_back(t, d);
    }
  }
  assert(seen.size() == 15);
  cout << "pivots";
  for (int v : seen)
    cout << " " << v;
  cout << endl;
}

void check_images(const Packet &x, const Witness &out) {
  const auto &packed = out.layout.value;
  assert(out.images.size() == 300 * 128);
  for (int image = 0; image < 300; ++image) {
    int t = image / 10, d = image % 10;
    auto z = [&, offset = t * 1024 * 128](int ix) -> I {
      return x[offset + ix];
    };
    Words value(128);
    for (int i = 0; i < 128; ++i) {
      value[i] = dot(128, 1024, d, i, z).first;
      test("T2", value[i], out.images[128 * image + i], i);
    }
    auto expected = pack(digits(value, 128, 16, 8));
    assert(equal(expected.begin(), expected.end(),
                 packed.begin() + (3312 + 8 * image) * 128));
  }
  cout << "T2 words checked " << out.images.size() << endl;
}

static void check_middle_at(const Packet &x, const vector<int> &rows,
                            const set<int> &prior, int row7_col) {
  const vector<pair<int, int>> schedule{{7, row7_col}, {15, 204}, {23, 46},
                                        {55, 32},      {3, 54},   {11, 88},
                                        {19, 236},     {59, 250}};
  for (auto [target, c] : schedule) {
    assert(!prior.count(c));
    for (const auto &entry : schedule) {
      int t = entry.first;
      auto it = find(rows.begin(), rows.end(), t);
      assert(it != rows.end());
      auto a = x.begin() + ((it - rows.begin()) * 256 + c) * D;
      if (t == target) {
        for (int k = 0; k < D; k += 4)
          assert(a[k] == -4);
      } else
        assert(none_of(a, a + D, [](int n) { return n != 0; }));
    }
  }
}

void check_pivots(const Packet &x, const set<int> &previous) {
  check_pivots_at(x, previous, 40);
}

void check_middle(const Packet &x, const vector<int> &rows,
                  const set<int> &prior) {
  check_middle_at(x, rows, prior, 68);
}

const set<int> constant_slots{145, 161, 641, 817, 993, 2385};

Packet source(int block, const vector<int> &slots) {
  Packet x(slots.size() * D);
  set<int> packets;
  for (size_t c = 0; c < slots.size(); ++c) {
    int s = slots[c];
    assert(s > 4 && s < 2560);
    assert(packets.insert(512 * block + s / 5).second);
    bool constant = block == 315 && constant_slots.count(s);
    for (int i = 0; i < D; ++i) {
      const I v = constant ? 32 : (i % 128 < 64 || i % 4 == 0) ? 4 : 0;
      I a = v * (1LL << (7 * (s % 5)));
      assert(a <= Q / 2 && repr(a, 128, 5) == a);
      for (int j = 0; j < 5; ++j) {
        int digit = ((a + 64) & 127) - 64;
        assert(digit == (j == s % 5 ? v : 0));
        a = (a - digit) / 128;
      }
      assert(!a);
      x[c * D + i] = v;
    }
  }
  return x;
}

int main() {
  int block, ns, nr;
  cin >> block >> ns >> nr;
  assert(cin && (block == 315 || block == 1016 || block == 1022));
  vector<int> slots(ns), rows(nr);
  for (int &v : slots)
    cin >> v;
  for (int &v : rows)
    cin >> v;
  FixedTape tape;
  u.resize(5242880);
  for (auto &word : u)
    word = tape.field();
  auto p1 = tape.point(), p2 = tape.point();
  Witness root(0, slots, Layout(rows, 256 * D), {});
  root.accept({block, source(block, slots), read_mask(64, 32)});
  root.finish();
  auto &x1 = root.layout.value;
  save("active.i8", x1);
  int col = block == 315 ? 9 : block == 1022 ? 106 : 40;
  assert((Z1 + 1024 * 256 * 11 + block * 11 * D) / D ==
         (block == 315 ? 79 : 109) * 256 + col);
  assert(rows.back() == 109);
  for (int s : slots) {
    int row = 6 * s / 256;
    auto it = find(rows.begin(), rows.end(), row);
    assert(it != rows.end());
    int start = ((it - rows.begin()) * 256 + 6 * s % 256) * D;
    if (block == 315 && constant_slots.count(s)) {
      for (int i = 0; i < D; ++i)
        assert(x1[start + i] == 0 && x1[start + D + i] == -4);
    } else
      for (int i = 0; i < D; i += 4)
        assert(x1[start + i] == -4);
  }
  if (block == 1022)
    check_middle(x1, rows, used);
  if (block == 315)
    check_middle_at(x1, rows, used, 218);
  Witness one(1, numbers(256), Layout({0}, 3908608), p1);
  for (int i = 0; i < nr; ++i) {
    auto offset = x1.begin() + i * 256 * D;
    one.accept({rows[i], Packet(offset, offset + 256 * D), read_mask(128, 16)});
  }
  one.finish();
  auto &x2 = one.layout.value;
  x2.resize(30 * 1024 * 128);
  check_low(x2, block == 315 ? 10 : col);
  save("x2.i8", x2);
  const auto previous = used;
  Witness two(2, numbers(1024), Layout({0}, 755712), p2);
  for (int i = 0; i < 30; ++i) {
    auto offset = x2.begin() + i * 1024 * 128;
    two.accept({i, Packet(offset, offset + 1024 * 128), read_mask(128, 1)});
  }
  two.finish();
  if (block == 1022)
    check_pivots(x2, previous);
  if (block == 315)
    check_pivots_at(x2, previous, 42);
  check_images(x2, two);
  save("x3.i8", two.layout.value);
  sample(two.layout.value);
}
