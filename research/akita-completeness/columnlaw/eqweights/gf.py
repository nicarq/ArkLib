"""Small finite fields K = F_p[X]/(modulus) by lookup tables, for the exhaustive checks."""
import itertools
import numpy as np

MODULUS = {(2, 2): (1, 1, 1), (2, 3): (1, 1, 0, 1), (3, 2): (1, 0, 1), (5, 2): (3, 0, 1), (7, 2): (1, 0, 1)}


class Field:
    def __init__(self, p, d):
        self.p, self.d, self.Q = p, d, p**d
        mod = (0, 1) if d == 1 else MODULUS[(p, d)]          # monic, low coefficient first
        self.coef = np.array(list(itertools.product(range(p), repeat=d)))[:, ::-1]  # element e has coef[e]
        index = lambda c: int(sum(int(v) * p**i for i, v in enumerate(c)))
        self.add = np.zeros((self.Q, self.Q), dtype=np.int64)
        self.mul = np.zeros((self.Q, self.Q), dtype=np.int64)
        for a in range(self.Q):
            for b in range(self.Q):
                self.add[a, b] = index((self.coef[a] + self.coef[b]) % p)
                prod = [0] * (2 * d - 1)
                for i in range(d):
                    for j in range(d):
                        prod[i + j] += int(self.coef[a][i]) * int(self.coef[b][j])
                for k in range(2 * d - 2, d - 1, -1):
                    c, prod[k] = prod[k], 0
                    for i in range(d):
                        prod[k - d + i] -= c * mod[i]
                self.mul[a, b] = index([v % p for v in prod[:d]])
        assert all(sorted(self.mul[a]) == list(range(self.Q)) for a in range(1, self.Q)), "modulus is reducible"
        self.neg = np.array([index((-self.coef[a]) % p) for a in range(self.Q)])
        self.tau = (self.coef * (np.arange(d) + 1)).sum(axis=1) % p   # a nonzero F_p-linear map K -> F_p
        self.scalar = np.array([index([s] + [0] * (d - 1)) for s in range(p)])

    def eq_weights(self, m):
        """Array of shape (Q^m, 2^m): eq_S(rho) for every point rho of K^m; bit i of S is variable i."""
        pts = np.array(list(itertools.product(range(self.Q), repeat=m)))
        w = np.ones((len(pts), 1), dtype=np.int64)            # the element 1 has index 1
        for i in range(m):
            x = pts[:, i:i + 1]
            one_minus = self.add[1, self.neg[x]]
            w = np.concatenate([self.mul[w, one_minus], self.mul[w, x]], axis=1)
        return pts, w

    def combine(self, table, weights):
        """sum_S table[S] * weights[:, S] in K, for a table with entries in F_p."""
        acc = np.zeros(weights.shape[0], dtype=np.int64)
        for S, c in enumerate(table):
            if c % self.p:
                acc = self.add[acc, self.mul[self.scalar[c % self.p], weights[:, S]]]
        return acc
