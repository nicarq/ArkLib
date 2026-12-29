from collections import defaultdict

assert __debug__
q = 2**32 - 99
A = range(-2, 3)
R = {i * pow(j, -1, q) % q for i in A if i for j in A if j}


def coeffs():
    return {
        (a, b, (n - a * m) * pow((b - a) * u, -1, q) % q)
        for a in R
        for b in R
        if a != b
        for u in A
        if u and a * u % q in [i % q for i in A]
        for m in A
        for n in A
        if (n - a * m) % q
    }


def trans(a, b, t):
    T = defaultdict(list)
    for m in A:
        for n in A:
            x = (n - a * m) * pow(b - a, -1, q) % q
            y = (m - x) * t % q
            T[x].append((y, m, n))
    return T


def raw(T):
    c = {0: 1}
    for _ in range(64):
        d = defaultdict(int)
        for x, v in c.items():
            for y, m, n in T[x]:
                d[y] += v
        c = d
    return c[0]


def check():
    for a, b, t in coeffs():
        u = b * t * pow(a, -1, q) % q
        if t in (1, q - 1) or u in (1, q - 1):
            continue
        assert raw(trans(a, b, t)) < 2**81


if __name__ == "__main__":
    check()
