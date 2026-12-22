from lift import S, cos_bound, exp_upper, F, upward
from math import ceil


def laplace():
    assert 2 * exp_upper(F(120**2, 2 * 2100)) < S * 74 // 1000
    assert 2 * exp_upper(F(1912**2, 2 * 54560)) < S // 10**12
    for a in range(1, 5):
        assert F(cos_bound(2 * a)[0], S) >= F(99969, 100000) ** (a * a)
    B = [max(abs(cos_bound(2 * k)[0]), abs(cos_bound(2 * k)[1])) for k in range(513)]
    c = []
    for k in range(1, 129):
        Y = [cos_bound(2 * k * x) for x in range(120, 136)]
        if k == 1:
            assert 2 * sum(r for l, r in Y) <= -F(12, 100) * 256 * S
        if k % 16 == 0 or k % 2 == 1 and k < 16:
            if k % 16:
                assert sum(r for l, r in Y) <= 0
            c.append(0)
        else:
            c.append(max(abs(sum(r for l, r in Y)), abs(sum(l for l, r in Y))))

    def pow_ceil(x, m):
        r = S
        while m:
            if m % 2:
                r = (r * x + S - 1) // S
            x = (x * x + S - 1) // S
            m //= 2
        return r

    def bound(a, V):
        return F(1, 16) + F(
            sum(v * pow_ceil(B[a * k], V // (a * a)) for k, v in enumerate(c, 1)),
            128 * S * S,
        )

    worst = F(0)
    for V in range(2100, 16000, 250):
        neg = F(12, 100) * F(99969, 100000) ** (V + 250)
        val = max(bound(a, V) for a in range(1, 5)) - neg
        if val > worst:
            worst = val
    last = max(bound(a, 16000) for a in range(1, 5))
    print("moderate, high ppm", ceil(worst * 10**6), ceil(last * 10**6))
    assert max(worst, last) <= F(74, 1000)


if __name__ == "__main__":
    laplace()
