from band import F, S, ceil, density, distribution, table

P = 2**64
D = 400
L = 16 * D


def ceildiv(x, y):
    return -(-x // y)


def single(n, cap):
    law = distribution(table, n, cap - 4816 * n)
    assert sum(w for _, w in law) == 1 << (512 * n)
    val = sum(v * w for v, w in law)
    out = [0] * L
    for v, w in law:
        i, r = divmod(v * D, S)
        if i < L:
            out[i] += (S - r) * w
        if i + 1 < L:
            out[i + 1] += r * w
    return F(val, S << 512 * n), [ceildiv(x * P, S << 512 * n) for x in out]


def mul(x, y):
    assert sum(x) * sum(y) < 1 << 136

    def packed(a):
        return int.from_bytes(b"".join(z.to_bytes(17, "little") for z in a), "little")

    u = packed(x)
    ans = (u * (u if x is y else packed(y))) & ((1 << (136 * L)) - 1)
    data = ans.to_bytes(17 * L, "little")
    return [
        ceildiv(int.from_bytes(data[i : i + 17], "little"), P)
        for i in range(0, 17 * L, 17)
    ]


def clip(cap):
    half = []
    for i in range(6):
        mean, row = single(i, cap)
        for _ in range(3):
            row = mul(row, row)
        half.append((mean, row))
    best = [F(0)] * L
    for i, (mi, ri) in enumerate(half):
        for mj, rj in half[i:]:
            law = mul(ri, rj)
            mean = (mi + mj) / 2
            acc = 0
            cost = 0
            for j in range(L):
                if j > L * 94 // 100:
                    v = mean * L - j + F(cost, P)
                    assert v >= 0
                    best[j] = max(best[j], v / (L - j))
                acc += law[j]
                cost += acc
    target = min(range(L * 94 // 100 + 1, L - 15), key=lambda j: best[j])
    t = F(target, L)
    out = t**4096 + density * best[target]
    return t, ceil(10**12 * out)


if __name__ == "__main__":
    for cap, expected in (
        (53000, 247135445),
        (53100, 1310356255),
        (53150, 2814444362),
        (53200, 5771801126),
    ):
        t, v = clip(cap)
        assert v == expected
        print(cap, t, v, flush=True)
