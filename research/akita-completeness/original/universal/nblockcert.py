from nblocks import D, L, cache, ceil, exp, ln, params
from ncurve import choices
from nweighted import upbits


def sumlevels(prices):
    mass = lambda i, h: 3 if i < h else 4
    prev = {}
    total = 0
    for (i, j), v in sorted(prices.items()):
        value = max(v, prev.get((i - 2, j), 0), prev.get((i, j - 2), 0))
        total += value * mass(i, 162) * mass(j, 110) / 2 ** (i + j)
        prev[i, j] = value
    return ceil(100 * upbits(ln(total * D("1.10"))))


def profile(idx, slopes):
    p, e = params(idx)
    out = {s: {} for s in slopes}

    def one(i, j):
        a, b, t, v = p(i)
        c, u = e(j)
        r = i + j - 4
        if r >= 162:
            return [0] * len(slopes)

        def h(s, o):
            return D(ceil(s * o * D("5.25e-13") * L * 10**15)) / 10**15

        def test(d, f, top, delta=1):
            o = (
                a
                + p.nonresponse_cap
                + ceil(max(0, b - p.nonresponse_cap) * delta)
                + ceil(c * d)
            )
            T = t + ceil(u * d)
            V = v + ceil(u * d)
            assert T >= V and o > a
            x = h(top, o)

            @cache
            def chord(y):
                return (
                    D(T - V) * ln(o / (o - y * a)) / a
                    + D(V) * ln((o - y * a) / ((1 - y) * o)) / (o - a)
                ) / 2 + ln(f)

            def val(y):
                return (chord(y) + (162 - r) * L) / y * x

            y = min(
                [
                    D(t) / 1000
                    for t in (825, 895, 930, 950, 966, 977, 985, 990, 993, 996)
                    if D(t) / 1000 < x
                ]
                + ([x] if x < 1 else []),
                key=val,
            )
            return val(y), o, y, chord

        opts = choices(2)
        cands = [test(*opts[0], slopes[-1])]
        if cands[0][2] >= D(".79"):
            for d, f in opts[1:]:
                cands.append(test(d, f, slopes[-1]))
            if r <= 100:
                for delta, fee in choices(12)[1:3]:
                    for d, f in opts[1:]:
                        cands.append(test(d, f * fee, slopes[-1], delta))
        _, o, y, chord = min(cands, key=lambda x: x[0])

        def at(s):
            x = h(s, o)
            ans = (
                exp(chord(x))
                if x <= y
                else exp(chord(y) + (x / y - 1) * (chord(y) + (162 - r) * L))
            )

            _, o0, _, f0 = cands[0]
            z = h(s, o0)
            if o0 != o and z < 1:
                ans = min(ans, exp(f0(z)))
            return ans

        return [at(s) for s in slopes]

    for i in range(2, 163, 2):
        for j in range(2, 111, 2):
            for s, v in zip(slopes, one(i, j)):
                out[s][i, j] = v
    table = [(s, sumlevels(out[s])) for s in slopes]
    print(idx, table, flush=True)
    return table


if __name__ == "__main__":
    profile(
        1,
        (
            100,
            150,
            200,
            250,
            300,
            325,
            340,
            350,
            360,
            370,
            380,
            390,
            400,
            410,
            420,
            430,
            440,
            450,
            460,
            470,
            480,
            500,
        ),
    )
    profile(
        0, (200, 300, 400, 500, 550, 575, 600, 630, 650, 675, 700, 725, 750, 775, 800)
    )
