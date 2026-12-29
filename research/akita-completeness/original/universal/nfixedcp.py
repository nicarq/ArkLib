from collections import Counter

from ncall import B
from nholder import D, allprice, cache, caps, choices, num, probs
from nswap import layout


def geometry(k):
    mode, f, n, cons, r, h = layout(k)
    count = (mode & 3).bit_count() + int(cons) + int(416 <= k < 432)
    return ((mode & 4, f, n, False, r, h), count)


groups = Counter(geometry(k) for k in range(512))


def single(n, k, j, stop=False):
    from ncall import num as callnum

    T = callnum if stop else num
    C = 1008000000 if stop else 1
    key, a = k
    factor = choices(sum(key[-2:]) - 2)[j][1]

    def one(b):
        @cache
        def point(i):
            t = caps(key, b, n, j, i)
            if t is None:
                return D(0)
            t, s, l, x = t
            return min(
                D(C),
                factor * T(t + 3211264 * a, s, l + 1432804 * a, x + 1432804 * a, n),
            )

        best = D(C) / 2**162

        def check(lo, hi):
            nonlocal best
            z = point(hi) * probs(lo) / 2**256
            if z <= best:
                return
            if hi <= lo + 1:
                best = z
                return
            mid = (lo + hi) // 2
            check(lo, mid)
            check(mid, hi)

        check(-21, 648)
        return D("1.04") * best

    return [one(b) for b in B]


if __name__ == "__main__":
    print(groups, flush=True)
    for n in (11500, 12000, 13000, 14000, 15000, 16000, 18000, 20000, 22000, 24000):
        v = [single(n, k, 2) for k in groups]
        print(n, allprice(v, groups), flush=True)
        caps.cache_clear()
