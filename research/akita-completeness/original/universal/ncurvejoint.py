from ncurve import (
    KNOTS,
    D,
    cache,
    ceil,
    choices,
    envelope,
    groups,
    layout,
    num,
    probs,
    prof,
)
from ntilt import TABLE, L, bits, exp, scales


@cache
def histories(idx, s):
    result = {}
    for q in range(-4, 153):
        sc = scales(idx, s, q + 8, 0, 1)
        if sc is None or sc[0] > D(2) ** (q // 2 + 15):
            break
        result[q] = sc
    Q = max(result, default=-5)
    extra = min(
        exp((D(s) * u * L / 100 - (t - s) * (Q - 1) * D(".6931471805599453")) / t)
        for t, u in TABLE[idx]
        if t > s
    )
    return result, Q, extra


def one(n, k, b, hist, Q):
    @cache
    def point(i, q):
        det, h, r, d, w = hist[q]
        val = prof(i, b, k, n)
        if val is None:
            return D(0)
        t, s, l, x = val
        tt = ceil(h * t)
        ll = ceil(h * l)

        def step(delta, coef):
            xx = l + ceil((x - l) * delta)
            ss = ceil(s * delta)
            st = ceil(h * ss + d * min(t + ss, w * xx))
            return coef * num(tt, st, ll, max(ll + 1, ceil(r * xx)), n)

        return det * min(1, min(step(*pair) for pair in choices(sum(k[-2:]) - 2)))

    cap = D(0)

    def check(lo, hi):
        nonlocal cap
        q = max(-4, (hi + 3) // 4)
        v = point(hi, q) * probs(lo) / 2**256
        if v <= cap:
            return
        if hi <= lo + 1:
            cap = v
            return
        m = (lo + hi) // 2
        check(lo, m)
        check(m, hi)

    if Q >= -4:
        check(-21, 4 * Q)
    point.cache_clear()
    return cap


def price(idx, s, n, k):
    hist, Q, extra = histories(idx, s)
    vals = {b: one(n, k, b, hist, Q) for b in KNOTS}
    return (
        D("1.10") * (D("1.13") * envelope(vals) + D(".003") * max(vals.values()))
        + extra
    )


if __name__ == "__main__":
    for idx, s in [(1, 100), (0, 200), (1, 150)]:
        for n in (15000, 20000, 12000, 16000):
            v = {k: price(idx, s, n, k) for k in groups}
            print(
                idx,
                s,
                n,
                histories(idx, s)[1],
                bits(max(v.values())),
                bits(sum(v[k] * groups[k] for k in groups)),
                bits(sum(v[layout((171 * (j - 2)) % 512)] for j in range(80))),
                flush=True,
            )
