#include <limits>
#include <set>

using TapeState = __uint128_t;
using Words = vector<I>;
using Packet = vector<Dig>;
using Mask = vector<pair<int, int>>;

template <class T> void save(const string &path, const vector<T> &x) {
  ofstream out(path, ios::binary);
  out.write(reinterpret_cast<const char *>(x.data()), sizeof(T) * x.size());
  assert(out);
}

struct FixedTape {
  TapeState state =
      (TapeState(0xafd28b0631cf2eaaULL) << 64) | 0xe96e7599e76e9baeULL;
  static constexpr TapeState increment =
      (TapeState(0xca12264137508229ULL) << 64) | 0xc1ea76e402ae90e1ULL;
  static constexpr TapeState multiplier =
      (TapeState(0x2360ed051fc65da4ULL) << 64) | 0x4385df649fccf645ULL;
  bool cached = false;
  uint32_t high = 0;

  uint32_t raw() {
    if (cached) {
      cached = false;
      return high;
    }
    state = state * multiplier + increment;
    U x = U(state) ^ U(state >> 64);
    int k = state >> 122;
    U value = (x >> k) | (x << ((64 - k) % 64));
    high = value >> 32;
    cached = true;
    return uint32_t(value);
  }

  uint32_t field() {
    while (true) {
      U v = U(raw()) * Q;
      if (uint32_t(v) >= 99)
        return v >> 32;
    }
  }

  vector<E> point() {
    vector<E> p(26);
    for (auto &a : p)
      for (auto &b : a)
        b = field();
    return p;
  }
};

vector<int> numbers(int n) {
  vector<int> v(n);
  iota(v.begin(), v.end(), 0);
  return v;
}

template <class T> void append(vector<T> &dst, const vector<T> &src) {
  dst.insert(dst.end(), src.begin(), src.end());
}

Packet digits(const Words &x, int d, int base, int n) {
  Packet y(x.size() * n);
  assert(x.size() % d == 0);
  int half = base / 2;
  for (size_t i = 0; i < x.size(); ++i) {
    I v = repr(x[i], base, n);
    for (int j = 0; j < n; ++j) {
      int digit = int((v + half) & (base - 1)) - half;
      y[i / d * d * n + j * d + i % d] = digit;
      v = (v - digit) / base;
    }
    assert(!v);
  }
  return y;
}

Packet pack(const Packet &x) {
  Packet y(x.size());
  assert(x.size() % 128 == 0);
  for (size_t i = 0; i < x.size(); ++i) {
    size_t a = i / 128 * 128 + 4 * (i % 16), j = i / 16 % 4;
    y[i] = !j ? x[a + i % 128 / 64 * 64]
              : (i % 128 < 64 ? x[a + j] + x[a + 64 + 4 - j]
                              : x[a + 64 + j] - x[a + 4 - j]);
  }
  return y;
}

struct Product {
  Words value, upper;
  void add(const Product &a) {
    append(value, a.value);
    append(upper, a.upper);
  }
};

set<int> used;

template <class T>
Product product(const vector<T> &x, int d, int cols, int row,
                const vector<int> &slots) {
  assert(x.size() == slots.size() * d);
  assert(x.size() <= size_t(numeric_limits<I>::max() / (2 * 1300 * Q)));
  Words a(2 * d, 0);
  for (size_t c = 0; c < slots.size(); ++c) {
    assert(0 <= slots[c] && slots[c] < cols);
    size_t start = (row * cols + slots[c]) * d;
    assert(start + d <= u.size());
    bool live = false;
    for (int i = 0; i < d; ++i) {
      I v = x[c * d + i];
      if (!v)
        continue;
      live = true;
      assert(abs(v) <= 1300);
      for (int k = 0; k < d; ++k)
        a[i + k] += v * u[start + k];
    }
    if (live)
      used.insert(start / 2048);
  }
  Product result;
  for (int i = 0; i < d; ++i) {
    result.value.push_back(mod(a[i] - a[i + d]));
    result.upper.push_back(mod(a[i + d]));
  }
  return result;
}

struct Group {
  int index;
  Packet data;
  Mask mask;
};

Mask read_mask(int width, int stride) {
  Mask m;
  for (int i = 0; i < width; ++i) {
    int v = 0;
    cin >> v;
    assert(cin && abs(v) <= (width == 64 ? 2 : 1));
    if (v)
      m.push_back({i * stride, v});
  }
  assert(m.size() == (width == 64 ? 41 : 31));
  return m;
}

vector<E> early_weights(const vector<E> &p) {
  vector<E> w;
  for (int j = 0; j < 256; ++j) {
    auto a = eq(p, 11, 8, j);
    for (int k = 0; k < 16; ++k)
      w.push_back(mul(a, eq(p, 0, 4, k)));
  }
  return w;
}

Words opening(int h, const Packet &x, const vector<E> &w) {
  if (!h)
    return Words(256);
  if (h == 1) {
    Words e(512);
    for (int j = 0; j < 256; ++j)
      for (int i = 0; i < 2048; ++i) {
        I v = x[j * 2048 + i];
        if (!v)
          continue;
        for (int k = 0; k < 4; ++k)
          e[128 * k + i / 16] += v * w[16 * j + i % 16][k];
      }
    for (I &v : e)
      v = mod(v);
    return e;
  }
  Words e(128);
  for (int j = 0; j < 1024; ++j)
    for (int r = 0; r < 8; ++r) {
      if (r == 4)
        continue;
      I a = r < 4 ? w[j][r] : -w[j][8 - r];
      for (int k = 0; k < 128; ++k) {
        int i = k + 16 * r;
        e[i % 128] += (i < 128 ? a : -a) * x[128 * j + k];
      }
    }
  for (I &v : e)
    v = mod(v);
  return e;
}

Packet bits(const Words &x) {
  Packet y(x.size() * 32);
  for (size_t i = 0; i < x.size(); ++i) {
    U t = mod(-x[i]);
    for (int k = 0; k < 32; ++k)
      y[k * x.size() + i] = -int((t >> k) & 1);
  }
  return y;
}

struct Pieces {
  int width;
  Packet letters;
  vector<int> slots;
  explicit Pieces(int d) : width(d) {}
  void add(int first, const Packet &v) {
    assert(v.size() % width == 0);
    append(letters, v);
    for (size_t i = 0; i < v.size() / width; ++i)
      slots.push_back(first + int(i));
  }
  Product times(int cols, int row) const {
    return product(letters, width, cols, row, slots);
  }
};

struct Layout {
  vector<int> rows;
  int width;
  Packet value;
  Layout(vector<int> indices, int n)
      : rows(indices), width(n), value(indices.size() * n) {}
  void write(int offset, const Packet &v) {
    int row = offset / width, position = offset % width;
    auto it = find(rows.begin(), rows.end(), row);
    assert(it != rows.end() && position + v.size() <= size_t(width));
    copy(v.begin(), v.end(),
         value.begin() + (it - rows.begin()) * width + position);
  }
};

constexpr int D = 2048;
constexpr int Z1 = 2560 * D * 6;

struct Witness {
  int h;
  L level;
  int outer, ew, tw;
  vector<int> positions;
  Layout layout;
  Words response, consistency, quotient;
  Pieces ed;
  vector<Pieces> td;
  vector<E> weights;
  Words images;

  Witness(int step, vector<int> slots, Layout output, const vector<E> &p)
      : h(step), level(lv[h]), outer(h < 2 ? 256 : 128),
        ew(h < 2 ? 4 * level.c : 128), tw(level.rows * level.d),
        positions(slots), layout(std::move(output)),
        response(slots.size() * level.d), consistency(ew), quotient(level.d),
        ed(outer), td(level.slices, Pieces(outer)) {
    if (h == 1)
      weights = early_weights(p);
    if (h == 2)
      for (int j = 0; j < 1024; ++j)
        weights.push_back(eq(p, 5, 10, j));
  }

  void accept(const Group &source) {
    int r = source.index;
    auto &s = level;
    int d = s.d;
    assert(source.data.size() == response.size());
    int slice = 0;
    while ((slice + 1) * s.blocks / s.slices <= r)
      ++slice;
    int local = r - slice * s.blocks / s.slices;
    int start = s.cols * d * s.z;
    vector<I> values;
    for (int j = 0; j < s.rows; ++j)
      append(values, product(source.data, d, s.cols, j, positions).value);
    if (h == 2)
      append(images, values);
    auto e = opening(h, source.data, weights);
    auto ehat = digits(e, outer, s.b, s.n);
    auto that = digits(values, outer, s.b, s.n);
    if (h)
      layout.write(start + r * ew * s.n, ehat);
    layout.write(start + (s.blocks * ew + r * tw) * s.n, that);
    ed.add(r * ew * s.n / outer, ehat);
    td[slice].add(local * tw * s.n / outer, that);
    for (auto [tap, v] : source.mask) {
      if (h < 2) {
        int a = tap / (s.d / s.c);
        for (int c = 0; c < ew; c += s.c)
          for (int i = 0; i < a; ++i)
            consistency[c + i] += v * e[c + s.c + i - a];
        for (int i = 0; i < tap; ++i)
          quotient[i] += v * values[d + i - tap];
      }
      for (size_t c = 0; c < positions.size(); ++c) {
        auto z = response.data() + c * d;
        auto x = source.data.data() + c * d;
        for (int i = 0; i < d - tap; ++i)
          z[i + tap] += v * x[i];
        for (int i = d - tap; i < d; ++i)
          z[i + tap - d] -= v * x[i];
      }
    }
  }

  void finish() {
    auto &s = level;
    auto [lo, hi] = minmax_element(response.begin(), response.end());
    assert(*lo >= (h ? -2184 : -149796) && *hi <= (h ? 1911 : 112347));
    cout << "L" << h << " range " << *lo << " " << *hi << endl;
    auto zd = digits(response, s.d, s.b, s.z);
    if (h == 0) {
      int width = s.d * s.z;
      for (size_t j = 0; j < positions.size(); ++j)
        layout.write(
            positions[j] * width,
            Packet(zd.begin() + j * width, zd.begin() + (j + 1) * width));
    } else
      layout.write(0, zd);
    int offset = s.cols * s.d * s.z + s.blocks * (ew + tw) * s.n;
    Packet tail;
    auto add_quotient = [&](const Words &a, int width) {
      append(tail, digits(a, width, s.b, s.n));
    };
    Product b, d;
    for (const auto &slice : td)
      for (int j = 0; j < s.br; ++j)
        b.add(slice.times(s.bc, j));
    for (int j = 0; j < s.dr; ++j)
      d.add(ed.times(s.dc, j));
    if (h < 2) {
      auto upper = product(response, s.d, s.cols, 0, positions).upper;
      for (int i = 0; i < s.d; ++i)
        quotient[i] -= upper[i];
      add_quotient(consistency, ew);
      add_quotient(quotient, s.d);
      add_quotient(b.upper, outer);
      add_quotient(d.upper, outer);
    }
    for (int width : {128, 64}) {
      auto f = bits(b.value), g = bits(d.value);
      append(tail, f);
      append(tail, g);
      int nf = f.size() / width, ng = g.size() / width;
      b = product(f, width, nf, 0, numbers(nf));
      d = product(g, width, ng, 0, numbers(ng));
      if (h < 2) {
        add_quotient(b.upper, width);
        add_quotient(d.upper, width);
      }
    }
    layout.write(offset, tail);
    assert(offset + tail.size() == size_t(h == 0   ? 57546368
                                          : h == 1 ? 3908608
                                                   : 755712));
    if (h)
      layout.value = pack(layout.value);
  }
};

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

void sample(const Packet &x) {
  ifstream in("sample.bin", ios::binary);
  if (!in)
    return;
  vector<int16_t> mask(12 * 128), y(512 * 128);
  int trials = 0, rejected = 0;
  while (in.read(reinterpret_cast<char *>(mask.data()),
                 mask.size() * sizeof(int16_t))) {
    fill(y.begin(), y.end(), 0);
    for (int b = 0; b < 12; ++b) {
      for (int c = 0; c < 512 && (b * 512 + c) < 5904; ++c) {
        auto a = x.data() + (b * 512 + c) * 128;
        if (none_of(a, a + 128, [](int i) { return i != 0; }))
          continue;
        auto r = y.data() + c * 128;
        for (int i = 0; i < 128; ++i) {
          int v = mask[128 * b + i];
          if (!v)
            continue;
          for (int j = 0; j < 128 - i; ++j)
            r[i + j] += v * a[j];
          for (int j = 128 - i; j < 128; ++j)
            r[i + j - 128] -= v * a[j];
        }
      }
    }
    ++trials;
    rejected += any_of(y.begin(), y.end(),
                       [](int value) { return value < -528 || value > 495; });
  }
  assert(in.eof() && !in.gcount());
  cout << "sample " << trials << " rejected " << rejected << endl;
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
