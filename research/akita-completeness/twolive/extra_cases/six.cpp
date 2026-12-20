#include "six.hpp"
int main(int argc, char **) {
  for (int a = 2; a <= 5; a++)
    for (int mode = 0; mode < 5; mode++) {
      int examined = 0, basic = 0, choices = 0, left = 0, pairs = 0;
      for (int b = 23; b <= 28; b++)
        for (int k = 0; k <= 3; k++) {
          Shape K(b, k, whole, true);
          Site site(K);
          for (int p = 1; p <= 211; p++) {
            Model s(a, 6, mode, p);
            if (s.q <= 0)
              continue;
            Budget cost(site, p, s.q);
            for (int M = 2; M <= middle; M += 2)
              if (number(M) >= 3) {
                Mixed probe(cost, s, M);
                examined++;
                if (!probe.basic())
                  continue;
                basic++;
                int options = 0;
                for (int T = 2; T <= middle; T += 2)
                  if (number(T) == 6 && (T & M)) {
                    int allowed = 0;
                    for (int A = T; A; A = (A - 1) & T)
                      if (number(A) == a && (A & M)) {
                        if (probe.fits(A, T))
                          allowed |= A;
                        if (!(M & T & ~allowed))
                          break;
                      }
                    if ((M & T & ~allowed))
                      continue;
                    choices++;
                    options |= middle ^ T;
                  }
                if (!options)
                  continue;
                left++;
                if (argc > 1)
                  cout << "case " << a << " " << mode << " " << b << " " << k
                       << " " << p << " " << M << " " << options << "\n";
                for (int i = 1; i <= 7; i++)
                  for (int j = 0; j <= 8; j++)
                    if (i < j || j == 0) {
                      int P = m2(i, j);
                      if (!(P & endpoints) && number(P & M) == 1)
                        continue;
                      pairs++;
                      assert(!probe.local(P));
                    }
              }
          }
        }
      cout << "count " << a << " " << mode << " " << examined << " " << basic
           << " " << choices << " " << left << " " << pairs << endl;
      if (a == 2 || mode == 2)
        assert(!left);
    }
}
