"""Exact small-parameter checks of the row-hash lemmas (rowhash.md, sections 2 to 4).

Toy model, standard library only. Field F_5. Setup tape U = (x, k): x has NX
entries (the analogue of setup rows 0-3), k has NK = 2 NR entries (the analogue
of one high row a). A root is a digit matrix M with NI rows. Image i is
z_i = <M_i, U>. Each image supplies two balanced base-3 digit slots at flat
positions 2i, 2i+1 of S1, which has NR rows of width NX. T1 = S1 x. The source
s holds the two digits of each T1 row, and the image is Y = <s, k>.
Everything is enumerated, no sampling.
"""
import cmath
import itertools
import random
import sys
from collections import Counter

P = 5


def dig(v):
    v = (v + 2) % P - 2
    d0 = (v + 1) % 3 - 1
    return d0, (v - d0) // 3


DIG = [dig(v) for v in range(P)]


def rank(rows):
    a = [[t % P for t in r] for r in rows if any(t % P for t in r)]
    r = 0
    for c in range(len(a[0]) if a else 0):
        piv = next((i for i in range(r, len(a)) if a[i][c]), None)
        if piv is None:
            continue
        a[r], a[piv] = a[piv], a[r]
        inv = pow(a[r][c], P - 2, P)
        a[r] = [t * inv % P for t in a[r]]
        for i in range(len(a)):
            if i != r and a[i][c]:
                f = a[i][c]
                a[i] = [(s - f * t) % P for s, t in zip(a[i], a[r])]
        r += 1
    return r


def lhl_exact():
    """Mean over the key of the distance from uniform of <digits(v), key>, v uniform in F_5."""
    tot = 0.0
    for k0 in range(P):
        for k1 in range(P):
            h = Counter((d0 * k0 + d1 * k1) % P for d0, d1 in DIG)
            tot += 0.5 * sum(abs(h.get(v, 0) / P - 1 / P) for v in range(P))
    return tot / P ** 2


class Toy:
    def __init__(self, nx, nr):
        assert (nx * nr) % 2 == 0
        self.nx, self.nr, self.ni, self.nk = nx, nr, nx * nr // 2, 2 * nr
        self.xs = list(itertools.product(range(P), repeat=nx))
        self.ks = list(itertools.product(range(P), repeat=self.nk))

    def s1(self, z):
        flat = [d for v in z for d in DIG[v]]
        return [flat[r * self.nx:(r + 1) * self.nx] for r in range(self.nr)]

    def run(self, name, M):
        nx, nr = self.nx, self.nr
        A = [row[:nx] for row in M]
        B = [row[nx:] for row in M]
        ra = rank(A)
        info = {}

        def look(z):
            if z not in info:
                S = self.s1(z)
                full = rank(A + S)
                info[z] = (S, full == ra + nr, full > rank(A + S[1:]))
            return info[z]

        ax = [tuple(sum(a * b for a, b in zip(row, x)) % P for row in A) for x in self.xs]
        n = len(self.xs)
        tv_yk = tv_h = 0.0
        bad = bad1 = 0
        fiber_ok = True
        hist_sy = Counter()
        per_key = []
        ny = P ** nr
        for k in self.ks:
            bk = [sum(a * b for a, b in zip(row, k)) % P for row in B]
            cy = Counter()
            fib = {}
            hh = {}
            for x, axv in zip(self.xs, ax):
                z = tuple((u + v) % P for u, v in zip(axv, bk))
                S, g, g1 = look(z)
                y = tuple(sum(a * b for a, b in zip(row, x)) % P for row in S)
                s = [d for v in y for d in DIG[v]]
                Y = sum(a * b for a, b in zip(s, k)) % P
                cy[y] += 1
                hist_sy[y, Y] += 1
                bad += not g
                bad1 += not g1
                if g:
                    fib.setdefault(z, Counter())[y] += 1
                hh.setdefault((z, y[1:]), Counter())[Y] += 1
            per_key.append(cy)
            tv_yk += 0.5 * (sum(abs(c / n - 1 / ny) for c in cy.values()) + (ny - len(cy)) / ny)
            for c in fib.values():
                fiber_ok &= len(c) == ny and len(set(c.values())) == 1
            for c in hh.values():
                t = sum(c.values())
                tv_h += 0.5 * sum(abs(c.get(v, 0) - t / P) for v in range(P)) / n
        N = n * len(self.ks)
        tv_yk /= len(self.ks)
        tv_h /= len(self.ks)
        tv_sy = 0.0
        for y in itertools.product(range(P), repeat=nr):
            zero = not any(d for v in y for d in DIG[v])
            for Y in range(P):
                ideal = (1 / ny if Y == 0 else 0) if zero else 1 / ny / P
                tv_sy += 0.5 * abs(hist_sy.get((y, Y), 0) / N - ideal)
        marg = Counter()
        for cy in per_key:
            marg.update(cy)
        dep = sum(0.5 * sum(abs(cy.get(y, 0) / n - c / N) for y, c in marg.items()) for cy in per_key) / len(self.ks)
        tv_sy0 = 0.0
        for y, c in marg.items():
            zero = not any(d for v in y for d in DIG[v])
            for Y in range(P):
                ideal = (c / N if Y == 0 else 0) if zero else c / N / P
                tv_sy0 += 0.5 * abs(hist_sy.get((y, Y), 0) / N - ideal)
        pb, pb1, e = bad / N, bad1 / N, lhl_exact()
        ok = tv_yk <= pb + 1e-12 and tv_sy <= pb + 1e-12 and fiber_ok and tv_h <= pb1 + e + 1e-12
        ok &= tv_sy0 <= dep + 1e-12
        print(f"{name:18s} rankA={ra} P(bad)={pb:.5f} TV(y,k)={tv_yk:.5f} TV(s,Y)={tv_sy:.5f} "
              f"fiber_uniform={fiber_ok} | dep={dep:.5f} TV0(s,Y)={tv_sy0:.5f} | P(bad')={pb1:.5f} TV(H,Y)={tv_h:.5f} lhl={e:.5f} | holds={ok}")
        return ok

    def characters(self, M, k):
        """Proposition 3: the character of T1 given k equals a list sum over z."""
        nx, nr = self.nx, self.nr
        A = [row[:nx] for row in M]
        c = [sum(a * b for a, b in zip(row[nx:], k)) % P for row in M]
        w = cmath.exp(2j * cmath.pi / P)
        table = {}
        for eta in itertools.product(range(P), repeat=self.ni):
            key = tuple(sum(e * row[j] for e, row in zip(eta, A)) % P for j in range(nx))
            table.setdefault(key, eta)
        pts = []
        for x in self.xs:
            z = tuple((sum(a * b for a, b in zip(row, x)) + cc) % P for row, cc in zip(A, c))
            S = self.s1(z)
            pts.append((z, tuple(sum(a * b for a, b in zip(row, x)) % P for row in S)))
        zvals = sorted(set(z for z, _ in pts))
        worst = 0.0
        for lam in itertools.product(range(P), repeat=nr):
            lhs = sum(w ** (sum(l * v for l, v in zip(lam, y)) % P) for _, y in pts) / len(pts)
            rhs = 0
            for z in zvals:
                S = self.s1(z)
                eta = table.get(tuple(sum(l * row[j] for l, row in zip(lam, S)) % P for j in range(nx)))
                if eta is not None:
                    rhs += w ** (sum(e * (zz - cc) for e, zz, cc in zip(eta, z, c)) % P)
            worst = max(worst, abs(lhs - rhs / len(zvals)))
        return worst


def roots(t):
    n = t.nx + t.nk
    E = lambda *idx: [int(j in idx) for j in range(n)]
    last = t.nx - 1            # the column where a straddling image leaves one slot in row 0
    mid = (t.nx - 1) // 2      # that image's index
    out = {
        'key-only (5.1)': [E(t.nx + i % t.nk) for i in range(t.ni)],
        'zero root': [E() for _ in range(t.ni)],
        'one image, x': [E(0)] + [E() for _ in range(t.ni - 1)],
        'x and key mixed': [E(0, t.nx)] + [E() for _ in range(t.ni - 2)] + [E(t.nx + 1)],
        'self-ref row 0': [E(last, t.nx) if i == mid else E() for i in range(t.ni)],
        'self-ref, no key': [E(last) if i == mid else E() for i in range(t.ni)],
        'self-ref + pin': [E(last, t.nx) if i == mid else E(t.nx) if i == t.ni - 1 else E() for i in range(t.ni)],
    }
    rng = random.Random(20261219 + t.nx)
    for j in range(3):
        out[f'random sparse {j}'] = [[rng.choice([-1, 1]) if rng.random() < .3 else 0 for _ in range(n)]
                                     for _ in range(t.ni)]
    return out


if __name__ == '__main__':
    allok = True
    for nx, nr in [(3, 2), (5, 2)]:
        t = Toy(nx, nr)
        print(f"# toy with {nx} x-entries, {nr} T1 rows, {t.ni} images, {t.nk} key entries, {P**(nx+t.nk)} tapes")
        rs = roots(t)
        names = list(rs) if nx == 3 else ['key-only (5.1)', 'x and key mixed', 'self-ref row 0', 'self-ref + pin',
                                         'random sparse 0', 'random sparse 1']
        for name in names:
            allok &= t.run(name, rs[name])
        worst = max(t.characters(rs[r], k) for r in ['x and key mixed', 'self-ref row 0', 'random sparse 1']
                    for k in [(0,) * t.nk, tuple(range(1, t.nk + 1)), (4,) + (1,) * (t.nk - 1)])
        print(f"character identity: largest deviation over 3 roots, 3 keys, {P**nr} frequencies = {worst:.2e}")
        allok &= worst < 1e-9
    print('ALL CHECKS HOLD' if allok else 'A CHECK FAILED')
    sys.exit(0 if allok else 1)
