from fractions import Fraction as F
from itertools import product
from math import factorial


def check(n):
    tape = [0, 1, 2]
    for p in (F(0), F(1, 100), F(1, 3), F(1, 2), F(9, 10), F(1)):
        q = 1 - p
        weights = [q, p / 3, 2 * p / 3]
        values = [F(0), F(-2), F(5)]
        default = F(3)
        mean = (values[1] + 2 * values[2]) / 3
        var = ((values[1] - mean) ** 2 + 2 * (values[2] - mean) ** 2) / 3
        cost = 0
        fail = 0
        for x in product(tape, repeat=n):
            prob = F(1)
            for i in x:
                prob *= weights[i]

            def score(t, values=values, default=default):
                first = next((k for k in t if k), 0)
                return values[first] if first else default

            f = score(x)
            V = 0
            K = next((i for i, y in enumerate(x) if y), n)
            for i in range(n):
                for y, w in enumerate(weights):
                    t = x[:i] + (y,) + x[i + 1 :]
                    V += w * max(f - score(t), 0) ** 2
                    fail += prob * w * max(int(not any(x)) - int(not any(t)), 0) ** 2
            assert V <= 49 * (1 + p * K)
            cost += prob * V
        assert cost == (1 + q) * (1 - q**n) * var + n * p * q**n * (
            (mean - default) ** 2 - var
        )
        assert fail == n * p * q**n


for n in range(1, 6):
    check(n)
N = 4096
theta = F(1, 2)
J = F(1, 1000)
target = F(1, 250)
a = 1 - theta - J / theta
assert (
    (J + theta**2 * a**N) / (J + theta**2)
    <= (J + theta**2 * (1 - theta) ** N) / (J + theta**2)
    < F(39841, 10**7)
    < target
)
tau = F(1, 200)
good = (1 - tau) ** N
assert good < F(13, 10**10)
k = F(1271, 1000)
p = 12
assert good + (2 * k * p) ** 6 * (F(56, 1000) / (theta - tau)) ** 12 < target
w = F(219, 10000)
x = (theta - tau) ** 2 / (2 * w)
assert good + F(1, 5000) + 1 / sum(x**i / factorial(i) for i in range(41)) < target
assert (1 - F(1, N)) ** (N - 1) < F(368, 1000)
assert 2 * F(17272, 10**14) + 2 * F(47198061, 10**10) < F(944, 100000)
print("finite resampling checks passed through 5 candidates")
print("N=4096, E pass >= .5, sufficient prices")
print("Product ES .001, moment ES p12 .056, Warnke .0219 with .0002 additive")
