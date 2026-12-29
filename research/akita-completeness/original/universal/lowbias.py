from math import comb

from actual import CYL, MASS, P, Q, abs_hat, cos_range, exp_up, upper, x

L = [1, 2, 3, 4, 8, 16, 129]
tilt = {
    1: [390, 185, 140, 120, 81, 60],
    2: [360, 185, 140, 120, 81, 60],
    4: [315, 150, 120, 102, 75, 56],
    8: [0, 0, 130, 85, 50, 33],
}


def limit(h, n, j, t):
    if t == 0:
        return Q(1)
    t = Q(t, 100)
    v = [exp_up(t * Q(cos_range(64 * h * i)[1], P)) for i in range(16)]
    A = Q(sum(v), 16 * P)
    B = sum(Q(sum(v[k::2]), 8 * P) ** 2 for k in range(2)) / 2
    assert B >= A * A
    w = upper(B**48 * A ** (n - 96))

    def ok(z):
        a = w * Q(exp_up(-t * n * Q(z, 1600000)), P) ** 16
        return (2 * a) ** j * comb(128, j) * 2**170 <= 1

    a, b = 0, 100000
    while a + 1 < b:
        c = (a + b) // 2
        if ok(c):
            b = c
        else:
            a = c
    return Q(b, 100000)


def contour(n, k, w):
    if w == 1:
        return Q(1)
    r = Q(420, 1000) - Q(8, 100) * w
    N = n + n % 2
    t = N // 2
    a = sum(
        comb(t, 2 * i)
        * comb(2 * i, i)
        * (r * w) ** (2 * i)
        * (1 + r * r) ** (t - 2 * i)
        for i in range(t // 2 + 1)
    )
    return min(Q(1), upper(a / (comb(n, k) * r**k)))


def grade(h, n, k):
    q = []
    for j, t in zip(L, tilt[h]):
        z = limit(h, n, j, t)
        q.append(contour(n, k, z))
    return upper(sum((b - a) * u * u for a, b, u in zip(L, L[1:], q)) / 128, 1)


coef = [2 * ((i + 8) % 16 - 8) ** 2 - 43 for i in x]
bound = 0
assert Q(2**32, 2**32 - 99) ** 2048 < Q(101, 100)
assert 109 * 128 * 8 * 4 * 6 * Q(101, 100) * Q(1, 2**170) + Q(1, 2**320) < Q(1, 2**148)
for h in [1, 2, 4, 8]:
    mh = sum(abs_hat(coef, i * 16) for i in range(1, 16) if i & -i == h) / 2
    rates = [grade(h, n, k) for n, k, _, _ in CYL[:4]]
    term = 224 * mh * sum(a * c[3] for a, c in zip(rates + [Q(1)] * 26, CYL)) / MASS
    print(h, float(mh), *[float(a) for a in rates], float(term))
    bound += term
print(float(bound))
assert bound < 56
