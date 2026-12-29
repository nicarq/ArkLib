from math import comb

assert __debug__
q = 2**32 - 99
D = 2048
blocks = (1007, 1008, *range(1015, 1023))
slots = tuple(64 * j + 63 for j in range(10))
trigger = (1023, 46, 8)
native = (*((b, p, 1) for b, p in zip(blocks, slots, strict=True)), trigger)


def digits(b, n, v):
    hi = min(q // 2, sum((b // 2 - 1) * b**j for j in range(n)))
    x = v % q
    if x > hi:
        x -= q
    result = []
    for _ in range(n):
        result.append((x + b // 2) % b - b // 2)
        x = (x + b // 2) // b
    assert x == 0
    return result


def check_native():
    entries = {}
    for b, p, digit in native:
        x = digit * 128 ** (p % 5)
        assert 0 < x < q // 2
        assert 0 <= b < 1024 and 0 <= p < 2560
        k = D * (512 * b + p // 5) + 1
        assert k < 2**30 and k not in entries
        entries[k] = x
        assert digits(128, 5, x) == [digit if j == p % 5 else 0 for j in range(5)]
        for j in range(5):
            assert (x + 64) % 128 - 64 == (digit if j == p % 5 else 0)
            x = (x + 64) // 128
        assert x == 0
    assert len({b for b, p, d in native}) == len(entries) == 11
    assert len({p for b, p, d in native}) == len(entries)
    assert all(k % 32 == 1 for k in entries)
    assert 32 * 63 + 1 < D
    assert 8 * 2 <= 112347
    assert 2**87 <= comb(64, 31) * comb(33, 10)
    assert 2**98 <= comb(128, 31)


def check_layout():
    rows = [[] for _ in range(256)]
    for b, p, digit in native:
        plane = 1 if digit == 8 else 0
        for a in (-2, -1, 0, 1, 2):
            x = digit * a
            for j in range(6):
                assert (x + 4) % 8 - 4 == (a if j == plane else 0)
                x = (x + 4) // 8
            assert x == 0
        r, c = divmod(6 * p + plane, 256)
        rows[c].append((r, b))
        for j in range(11):
            r, c = divmod(16768 + 11 * b + j, 256)
            rows[c].append((r, b))
    assert 16768 + 1024 * 11 == 28032
    assert 57546368 <= 28099 * D
    for j in range(28032, 28099):
        r, c = divmod(j, 256)
        rows[c].append((r, -1))
    assert all(not rows[c] for c in range(21))
    assert rows[21] == [(1, 1023)]
    assert 3 * 21 == 63 and 64 * 16 == 1024
    assert max(map(len, rows)) <= 6
    assert 6 * 31 * 4 < 1911
    for b in blocks:
        r, c = divmod(16768 + 11 * b, 256)
        assert r in (108, 109)
        assert c + 11 <= 256
        assert all(rows[j] == [(r, b)] for j in range(c, c + 11))
        assert 64 <= 3 * c and 3 * (c + 11) <= 768
        print(b, r, c, 3 * c // 64, (3 * (c + 11) - 1) // 64)
    for band, slot in enumerate(slots):
        assert (1024 * band + 63 * 16) * 128 == slot * D
    assert 2 * 31 < 1911
    assert 2 * 16**2 < q
    assert q**128 > 2**4095
    assert (128 + 129 * 2) == 386
    assert (128 + 129 * 3) == 515
    assert 4095 - 386 == 3709
    assert 4095 * 10 - 515 == 40435


def exact():
    assert 11 * 946 + 2 == 8 * (5 * 256 + 21)
    assert divmod(16768 + 11 * 7, 256) == (65, 205)
    assert divmod(16768 + 11 * 946, 256) == (106, 38)
    assert 6 * 5 + 2 == 32
    assert digits(128, 5, q - 64) == [-64, 0, 0, 0, 0]
    assert digits(8, 11, q - 64) == [0, 0, -1] + [0] * 8
    for a in range(-2, 3):
        assert digits(8, 6, -64 * a) == [0, 0, -a, 0, 0, 0]
        assert digits(8, 6, a) == [a] + [0] * 5
    for a in (-1, 0, 1):
        assert digits(16, 3, -a) == [-a, 0, 0]
    assert 11 * 3 * 16 + 16 == 544
    for slot in slots:
        assert 6 * slot % 256 in (122, 250)
        assert slot // 5 != 1
        active = [6 * 5 + 2, 6 * slot, 15360 + (11 * 946 + 2) // 8]
        for a in (7, 946):
            active.extend(range(16768 + 11 * a, 16768 + 11 * (a + 1)))
        active.extend(range(28032, 28099))
        assert [j for j in active if j % 256 < 22] == [256 * 65 + 21]
        assert [j for j in active if 205 <= j % 256 < 216] == list(
            range(256 * 65 + 205, 256 * 65 + 216)
        )
        assert len({j % 256 for j in active}) == len(active)
        assert all(0 <= j < 110 * 256 for j in active)
        assert 64 * 2 < 112347
        assert 4 * 31 < 1911
        assert digits(128, 5, 128 ** (slot % 5)) == [
            int(j == slot % 5) for j in range(5)
        ]
    assert (2**32) ** 128 < 2 * q**128
    for i in (1, 3):
        assert 400 * i - 101 * i * i - 8 > 272


if __name__ == "__main__":
    exact()
    check_native()
    check_layout()
