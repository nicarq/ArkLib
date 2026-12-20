#include "law/prefix.hpp"

int main() {
  for (Z sign : {ii, -ii}) {
    for (int j = 0; j < 128; ++j) {
      P unit(128);
      unit[j] = 1;
      P packed = pack(unit);
      for (int k = 0; k < 64; ++k)
        cout << mod(packed[k] + sign * packed[k + 64])
             << (k == 63 ? '\n' : ' ');
    }
  }
}
