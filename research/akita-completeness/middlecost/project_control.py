from project import PQ, F, K, Q, ceil, rank


def productK(a, b):
    c = [0] * 4
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            if i * j == 0:
                c[i + j] += x * y
            else:
                c[abs(i - j)] += (2 if i == j else 1) * x * y
                if i + j < 4:
                    c[i + j] += x * y
                if i + j > 4:
                    c[8 - i - j] -= x * y
    return tuple(x % Q for x in c)


def powK(x, n):
    v = (1, 0, 0, 0)
    while n:
        if n % 2:
            v = productK(v, x)
        x = productK(x, x)
        n //= 2
    return v


def lane_map():
    e = (1, 0, 0, 0)
    factors = [e]
    for odds in ((0, 1, 0, 0), (0, 0, 1, 0)):
        w = tuple((x + y) % Q for x, y in zip(e, odds))
        t = powK(w, Q**4 - 2)
        assert productK(t, w) == e
        r = productK(odds, t)
        factors = [productK(x, t) for x in factors] + [productK(x, r) for x in factors]
    assert rank(factors) == 4
    print("lane weights over the four field coordinates", factors, flush=True)
    return factors


def witness():
    factors = lane_map()
    for z in [[1] + [0] * 63, [2048, -2048, -4, 4, 64, -64, 512, -512] * 8]:
        for start in (0, 32):
            packed = []
            for r in range(start, start + 17):
                lanes = []
                for l in range(4):
                    exponent = 32 * ((4 * r + l) % 64) + l
                    values = [0] * 128
                    for k, x in enumerate(z):
                        wrap, index = divmod(32 * k + exponent, 2048)
                        assert index % 16 == l
                        values[index // 16] = x * (1 - 2 * wrap)
                    digit_planes = [[] for _ in range(6)]
                    for v in values:
                        for i in range(6):
                            t = (v + 4) % 8 - 4
                            digit_planes[i].append(t)
                            v = (v - t) // 8
                        assert v == 0
                    lanes.append(
                        [
                            sum(
                                pow(8, 6 + 2 * r + d, Q) * digit_planes[d][u]
                                for d in range(6)
                            )
                            % Q
                            for u in range(128)
                        ]
                    )
                for b in range(4):
                    row = [
                        sum(lanes[l][u] * factors[l][b] for l in range(4)) % Q
                        for u in range(128)
                    ]
                    assert not any(row[1::2])
                    packed.append(row[::2])
            assert (
                rank(
                    [
                        [(a - b) % Q for a, b in zip(row, packed[0])]
                        for row in packed[1:]
                    ]
                )
                == 64
            )
    print("affine row rank on both support edge cases in both blocks", 64, flush=True)


def point_and_high():
    for z in range(-14880, 14881):
        low = (z + 8) % 16 - 8
        carry = (z - low) // 16
        middle = (carry + 8) % 16 - 8
        high = (carry - middle) // 16
        assert high == (z + 136) // 256
    for i in range(11):
        for l in range(4):
            for r in range(128):
                source = 2048 * i + 16 * r + l
                w, d = divmod(source, 256)
                g, y = divmod(w, 11)
                assert 0 <= g < 8 and (g * 11 + y) * 256 + d == source
    assert (
        ceil(
            K
            * (
                PQ
                * (
                    32 * F(5 * 8**10, Q) ** 128 * F(1, 5**48)
                    + F(1152, Q)
                    + F(218, 2**289)
                )
                + F(172, 10**17)
            )
            * 10**9
        )
        == 3363
    )
    print("raw high extension and opening fees checked", flush=True)


if __name__ == "__main__":
    witness()
    point_and_high()
