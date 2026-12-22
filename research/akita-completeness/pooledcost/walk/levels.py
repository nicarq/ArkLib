from fractions import Fraction as F
from math import ceil
from degree import b, d, S, rr, up

V0 = 7726610880
H = rr * (S - d * V0)
W2 = (rr * S) ** 2 * b / (16 * d)
A = rr * b * S / (2 * d)
rho = F(19, 40)


def ten(x, T=10**18):
    assert x >= 0
    lo, hi = 0, T
    while hi**10 * x.denominator < x.numerator * T**10:
        hi *= 2
    while hi - lo > 1:
        n = (hi + lo) // 2
        if n**10 * x.denominator >= x.numerator * T**10:
            hi = n
        else:
            lo = n
    assert F(hi, T) ** 10 >= x
    return F(hi, T)


def cap2(j):
    return min(A * A, W2 / (2**j - 1))


def base(lam):
    return 4 * lam * W2 + 4 * (1 - lam) * A * A


def finite(L):
    Z = 1 - F(1, 2**L)
    eta = F(1, 3) * (1 + F(1, 2**L))
    c = sum(cap2(j) * Z * 2**j for j in range(1, L + 1))
    return ceil(10**9 * up(W2 / F(2**L), 10**27)), F(L, Z), base(eta), c


def exact(J=11):
    power = ten(1 / (rho**8 * 2**9))
    assert power < 1
    tail = ten(cap2(J) ** 9 / ((1 - rho) * rho ** (J - 1)) ** 8) / (1 - power)
    start = sum(
        ten(cap2(j) ** 9 / ((1 - rho) * rho ** (j - 1)) ** 8) for j in range(1, J)
    )
    eta = (1 - rho) / (2 - rho)
    print(
        "infinite: expected draws, eta, quadratic base remainder, geometric ratio, correction moment"
    )
    print(
        2 * (1 - rho) / (1 - 2 * rho),
        eta,
        float(base(eta)),
        float(power),
        float(tail + start),
    )
    assert base(eta) <= F(34, 1000)
    assert tail + start < F(986, 1000)


def main():
    print("H, W^2, max Rp/2", float(H), float(W2), float(A))
    assert H < F(12375, 1000)
    print(
        "L, maximum draws, expected draws, width ppb, E B² remainder, correction second moment, combined remainder"
    )
    for L in [22, 24, 28, 30, 32, 36, 40, 44, 48, 52, 55]:
        e, n, u, v = finite(L)
        print(L, 2**L, float(n), e, float(u), float(v), ceil((u + v) * 1000) / 1000)
    exact()


if __name__ == "__main__":
    main()
