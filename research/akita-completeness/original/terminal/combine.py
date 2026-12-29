from law import F, comb, log2, p, rr

assert __debug__


def design(h):
    assert h in (4, 5)
    group = 128 if h == 4 else 64
    m = group if h == 4 else 61
    start, end = (3312, 5712) if h == 4 else (1108, 1780)
    chosen = []
    for j in range(m):
        for r in range(4):
            c = group * r + j
            cells = range(start, end)
            for i in range(c, end, 4 * group):
                if i not in cells:
                    continue
                if h == 5:
                    high = i + 6 - (i - start) % 7
                    if high % group <= j:
                        continue
                    assert i < high < end
                chosen.append(i)
                break
            else:
                raise AssertionError((h, r, j))
    assert len(set(chosen)) == 4 * m
    print(h, "columns", m, "donors", len(chosen))
    return m


def bound(h):
    m = design(h)
    a = 16 if h == 4 else 32
    st = 1
    for i in range(1, 13):
        st *= F(1, 1 - F(1, a**i))
    price = (
        4096
        * rr ** (128 * (300 if h == 4 else 96) + 768)
        * comb(512, 12)
        * st
        * F(1, a ** (m - 12))
    )
    print(h, "failure exponent", -log2(price))
    assert price < F(1, 2 ** (372 if h == 4 else 153))
    return price


if __name__ == "__main__":
    assert comb(128, 31) > 2**98
    assert (
        p % 8 == 5
        and all(pow(p, i, 256) != 1 for i in range(1, 64))
        and pow(p, 64, 256) == 1
    )
    for b, n, lo, hi in [
        (16, 3, -2184, 1911),
        (32, 2, -528, 495),
        (64, 2, -2080, 2015),
    ]:
        assert lo == -(b // 2) * sum(b**i for i in range(n))
        assert hi == (b // 2 - 1) * sum(b**i for i in range(n))
    p4 = bound(4)
    p5 = bound(5)


def triples():
    for r in range(6):
        starts = [j for j in range(510) if (r * 512 + j) % 3 == 0]
        assert len(starts) == 170
        chosen = {(r * 512 + j) // 3 for j in starts}
        assert len(chosen) == 170 and min(chosen) >= 0 and max(chosen) < 1024
        for j in starts:
            assert all((r * 512 + j + t) // 3 in chosen for t in range(3))
            assert all(
                (s * 512 + j + t) // 3 not in chosen
                for s in range(6)
                if s != r
                for t in range(3)
            )
    st = F(1)
    for i in range(1, 13):
        st *= F(1, 1 - F(1, 16**i))
    assert rr ** (110 * 2048) < 2
    cost = 2 * 4096 * 6 * comb(768, 12) * st * F(1, 16**158)
    print("3 beyond donor exception, failure exponent", -log2(cost))
    assert cost < F(1, 2**530)


if __name__ == "__main__":
    triples()
