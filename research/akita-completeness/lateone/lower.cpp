#include "shapes.hpp"

#ifdef NDEBUG
#error Run the arithmetic with assertions enabled
#endif

void below_floor(int a) {
  int m = a + 1, profiles = 0, candidates = 0, masks = 0;
  int limit = min(192, (9 * 64 + 17 - 11 * (8 * m - a)) / 2);
  for (int block = 23; block <= 28; block++)
    for (int band = 0; band < 4; band++) {
      Graph G(511, block, band);
      for (int o = 0; o <= limit; o++) {
        G.prepare(o);
        int top = G.top();
        for (int p = 8 * m - a + o; p <= top; p++)
          for (int mode = 0; mode < 4; mode++) {
            Test t(G, a, m, mode, p);
            if (!t.valid() || !t.fits())
              continue;
            ++profiles;
            int floor = a + t.lo - p;
            for (int f = 2; f < floor; f++) {
              ++candidates;
              eachsub(I, [&](int low) {
                if (!t.fits(low))
                  return;
                ++masks;
                Probe q(t, f, low);
                assert(!q.init());
              });
            }
          }
      }
    }
  cout << "rank " << a << " projected " << m << " profiles " << profiles
       << " below-floor candidates " << candidates << " ordinary masks "
       << masks << " survivors 0\n";
}

int main() {
  below_floor(3);
  below_floor(4);
}
