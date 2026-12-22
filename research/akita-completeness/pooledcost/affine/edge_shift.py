from capacities import bits, budget, layout, margin


def supports():
    common = set()
    carries = set()
    for r in range(8):
        for k in range(256):
            y = 8 * k + r
            for u in [r, r + 8] if r < 4 else [r]:
                start = max(0, y - u)
                offset = max(0, u - y)
                assert start % 8 == 0 and offset in (0, 8)
                common.add(("B", start, offset))
                assert offset == 8 or u + 2047 - y - 1 < 2048
                assert (y + 1 - y - 1 + u, 2047 - y - 1 + u) == (
                    y + 1 - start - 1 + offset,
                    2047 - start - 1 + offset,
                )
                for a in range(start + 1, y + 1):
                    power = a - start - 1 + offset
                    assert 0 <= power <= 10
                    carries.add(power)
                    if a % 32 == 0:
                        common.add(("M", a, power))
    assert len(common) == 320 and carries == set(range(11))
    for paired in (False, True):
        offsets = [0, 64] if paired else [0]
        labels = [v for v in range(128) if not paired or v % 8 < 4]
        used = [a + v * 16 + r for a in offsets for r in carries for v in labels]
        assert len(used) == len(set(used)) == 1408 and max(used) < 2048
    print(
        "common vectors, boundary coefficients, disjoint shifted coefficients",
        len(common),
        len(carries),
        len(used),
    )


def strengthened(block, delta, single, b, index=1):
    if block != 6:
        return margin(block, delta, single, b, index)
    J, h, _, d = layout(block)
    z = min(16384 + 128 * delta, 32768 // index)
    copies = 2 if single else 1
    zcost = z + copies * (704 + 320) + (32768 - z) // (128 // copies)
    g = 256 * J // copies - zcost // (8 * copies)
    kappa = 20 if single else 32
    return budget(g, kappa, h, d, delta, b)


def projected(block, delta, single, index):
    return bits(block, delta, single, index, test=strengthened)


def main():
    supports()
    print("block-6 margins and exponents")
    for t in range(9):
        for s in (False, True):
            vals = [projected(6, t, s, j) for j in range(1, 11)]
            print(t, "one" if s else "both", *vals)
            if not s:
                assert min(vals) >= 85
                assert min(vals if t <= 7 else vals[2:]) >= 143
    for t in [7, 8]:
        for j in [1, 2, 3]:
            for b in [85, 143]:
                print(
                    "delta index b margin g w sum correction",
                    t,
                    j,
                    b,
                    *strengthened(6, t, False, b, j),
                )
    assert strengthened(6, 8, False, 85, 1) == (22, 3057, 114, 9429, 64)
    print(
        "split count by one-component threshold, best of baseline and shifted calculation"
    )
    for block in range(12):
        print(
            block,
            [
                sum(
                    max(bits(block, t, True, j), projected(block, t, True, j)) < 14
                    for j in range(1, 11)
                )
                for t in range(9)
            ],
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions to check the certificate")
    main()
