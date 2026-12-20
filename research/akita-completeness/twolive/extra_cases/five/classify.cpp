#include "evidence.hpp"
int main() {
  initpos();
  vector<Dual> list;
  generate_duals(1, {}, list);
  vector<int> index[256];
  for (int M = 2; M <= middle; M += 2)
    if (number(M) >= 3)
      for (int i = 0; i < int(list.size()); i++)
        if (list[i].allows(M))
          index[M].push_back(i);
  cerr << "duals " << list.size() << endl;
  struct Raw {
    int mode, b, k, p, M, options;
  };
  vector<Raw> rows;
  string line;
  while (getline(cin, line)) {
    stringstream stream(line);
    string label;
    int a;
    Raw r;
    stream >> label >> a;
    if (label != "case" || a != 5)
      continue;
    stream >> r.mode >> r.b >> r.k >> r.p >> r.M >> r.options;
    rows.push_back(r);
  }
  assert(rows.size() == 37424);
  int n = 0;
  long long ct[5][6]{};
  while (n < int(rows.size())) {
    auto z = rows[n];
    Shape K(z.b, z.k, whole, true);
    Site site(K);
    Model s(5, 6, z.mode, z.p);
    Strict c(site, z.p, s.q);
    while (n < int(rows.size()) && rows[n].mode == z.mode && rows[n].b == z.b &&
           rows[n].k == z.k && rows[n].p == z.p) {
      auto r = rows[n++];
      auto &w = ct[r.mode];
      w[0]++;
      Trial t(c, s, r.M, r.options);
      bool initial = false, passed = false;

      auto &first = t.get(0);
      if (!first.every)
        continue;
      w[1]++;
      for (int i : index[r.M]) {
        auto &d = list[i];
        if (d.pairs & ~first.every)
          continue;
        int pool = t.allowed(d, 0);
        if (!pool)
          continue;
        initial = true;
        w[3]++;
        int must = d.loops;
        bits(middle ^ d.col, [&](int i) {
          if (d.neigh[i] & ~pool)
            must |= 1 << i;
        });
        if (!t.allowed(d, must))
          continue;
        int col = d.col, rest = middle & ~must & ~col;
        int maxMarks = r.mode == 3 ? 1 : r.mode == 4 ? 4 : r.mode ? 3 : 2;
        subs(col, [&](int marks) {
          if (number(marks) > maxMarks)
            return;
          int baseline = must | (col ^ marks);
          if (!t.allowed(d, baseline))
            return;
          subs(rest, [&](int extra) {
            int low = baseline | extra;
            int E = t.final(low, d, pool);
            if (!E)
              return;
            assert(r.mode <= 1 && !(r.M & low));
            w[4]++;
            cout << r.mode << " " << r.b << " " << r.k << " " << r.p << " "
                 << r.M << " " << r.options << " " << i << " " << E << " "
                 << low << " " << d.col << " " << d.loops << " " << d.par;
            for (int a : d.classes)
              cout << " " << a;
            cout << "\n";
            passed = true;
          });
        });
      }
      w[2] += initial;
      w[5] += passed;
    }
  }
  for (int i = 0; i < 5; i++) {
    cerr << i;
    for (auto x : ct[i])
      cerr << " " << x;
    cerr << endl;
  }
}
