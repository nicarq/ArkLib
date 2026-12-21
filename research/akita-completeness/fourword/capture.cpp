#include "assembly.hpp"

void save(const string &path, const P &values) {
  ofstream out(path, ios::binary);
  for (Z v : values) {
    assert(v >= -128 && v <= 127);
    out.put(char(int8_t(v)));
  }
  assert(out.good());
}

int main() {
  History p(loadTape("fixture"));
  save("s2", p.S2);
  save("digits", p.E);
  ofstream out("open");
  for (const auto &w : p.coins.eq(85, 10)) {
    for (Z x : w)
      out << x << ' ';
    out << '\n';
  }
  for (Z x : p.e2)
    out << x << '\n';
  assert(out.good());
}
