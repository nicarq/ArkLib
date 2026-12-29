import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "universal"))
from cohort import B, N, P, Q, S, cache, ceil, exp_up, low, power_up, profile, verify
from signtier import root

assert __debug__


def index(d, j):
    cost = Q(".2625") * Q(".073") * Q("4.896") ** 2 * d / Q(".693")
    return ceil(cost + j + 2 * root(cost * j))


@cache
def shifted(t, d, n):
    p = Q(3, 32)
    b = int(p * n)
    u = t / (1 - p) * 224 * B / 1000
    x = exp_up(u) - P - P * u
    D = [power_up(low(r, t / p), b) for r in (2, 4, 8, 16)]
    assert D == sorted(D)
    tail = power_up(exp_up(u), n - b) * D[-1]
    C = 0
    row = profile(d)
    for j in range(1, N + 1):
        k = index(d, j)
        if k > N:
            C += tail * (1 << (N - j + 1))
            break
        x1, y = row[k]
        r = sum(k > h * d for h in (29, 118, 129))
        z = P + ceil(P * u * x1 / S + x * Q(y, S) ** 2)
        C += D[r] * power_up(z, n - b) * (1 << (N - j))
    v = Q(C, (P**2) << N)
    lo, hi = 0, 1000000
    while hi - lo > 1:
        k = (lo + hi) // 2
        if v * exp_up(Q(-k, 1000)) <= P:
            hi = k
        else:
            lo = k
    assert v * exp_up(Q(-hi, 1000)) <= P
    print(d, n, hi, flush=True)
    return hi


def check():
    t = Q("54.25") * Q(96, 10**9) / Q(".70")
    R = Q(17, 20)
    u = shifted(8 * t * R, 3, 128)
    v = shifted(8 * t / R, 4, 128)
    x = shifted(8 * t, 4, 128)
    y = shifted(16 * t, 4, 64)
    w = Q(5 * (u + v) + 4 * x + 2 * y, 16000)
    assert w <= Q("9.8465625")
    return w


def total(wprice, n):
    from extprice import cost

    t = Q("54.25") * Q(96, 10**9) / Q(".70")
    table = [(0, 0), (t, wprice + Q(".011"))]
    fixed = sum(cost(96, 180, 800, 70, 14, table=table)) + Q(".01")
    u = Q(".525") * t * 5 * 800000000 / 42325
    G = Q(".2625") * Q("4.896") ** 2 * n / 2
    K = fixed + G * (1 + Q(".14") * u / (1 - u))
    print(n, float(fixed), float(u), float(G), float(K))
    return K


if __name__ == "__main__":
    verify()
    w = check()
    for n, X, b, c in [
        (18, 16991, 2228, 2231),
        (16, 16310, 2242, 2245),
        (15, 15970, 2249, 2252),
        (14, 15630, 2256, 2259),
        (12, 14949, 2269, 2273),
    ]:
        K = Q(X, 1000)
        assert total(w, Q(n, 10)) <= K
        for L, J, u in [(23, Q("13.51"), b), (Q("24.1"), Q("10.24"), c)]:
            assert (
                exp_up(Q("10.09") - J) + exp_up(K + Q("4.896") * (Q(u, 100) - L) - J)
                <= P
            )
