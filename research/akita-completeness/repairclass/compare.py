from fractions import Fraction
from math import comb

Q = 2**32 - 99
DEFICIT = 47
RANK = 37


def check_response():
    for block in range(6, 10):
        blocked = set()
        counts = []
        for a in range(10):
            seen = {(64 * a + k) // 11 for k in range(4, 64)}
            assert max(seen) < 59
            choices = set()
            for i in range(1024):
                if i % 128 in seen:
                    continue
                row, start = divmod(16768 + 11 * i, 256)
                if row >= 109:
                    continue
                offsets = [
                    3 * j - 64 * block for j in range(start, min(start + 11, 256))
                ]
                if any(
                    sum(t <= k <= 62 for k in offsets) >= h
                    for t, h in ((4, 9), (32, 8))
                ):
                    choices.add(i)
            blocked.update(i % 128 for i in choices if i % 128 >= 59)
            counts.append(len(choices))
        assert min(counts) > DEFICIT
        assert 69 - DEFICIT - len(blocked) >= 8
        print("response", block, min(counts), len(blocked))
    assert 2 * 99 * 1024 * 2048 < 2**32
    ratio = Fraction(Q**48, 8**640)
    assert 2 * ratio / (1 - ratio) < Fraction(1, 2**382)
    for slots, charge, bits in ((9, 2813, 4100), (8, 2558, 2050)):
        count = Q**128 * 16**charge + 2 * Q**64 * 256**charge
        numerator = count**2 * 8 ** (256 * (88 - 8 * slots))
        assert numerator * 2**bits < Q**2048
        assert numerator * 8 ** (256 * 8) > Q**2048
        print("response slots, charge, margin", slots, charge, bits)


def check_fifteen():
    assert all(256 <= 6 * k <= 1024 - 6 for k in range(43, 170))
    cases = 0
    for h in range(2, 7):
        for t in range(h, h + 5):
            e = h + (t - h + 1) // 2
            assert t + 14 <= 8 * e
            risk = Q**128 * 16 ** (1024 * t + 6646)
            risk += 2 * Q**64 * 256 ** (512 * t + 6646)
            assert 9 * 2**2100 * risk < Q ** (1024 * e)
            cases += 1
    print("block 15 interior and total rank cases", cases)


def digits(start):
    minimum = 24 * 256
    seen = set()
    for row in range(65, 109):
        labels = set()
        cost = 0
        for j in range(start, 256):
            i, u = divmod(256 * row + j - 16768, 11)
            if i < 0:
                assert row == 65 and j < 128
                continue
            assert 0 <= i < 1024 and i not in seen
            labels.add(i)
            for tap in range(8):
                cost += 3 - ((8 * u + tap) % 11 == 10)
        seen.update(labels)
        if row >= 66:
            minimum = min(minimum, cost)
    return minimum


def check_rows():
    b, c = digits(16), digits(224)
    assert (b, c) == (5585, 744)
    delta = 32768 * DEFICIT
    first = 2 * 256 * (b - 24 * 107) - delta
    second = 23 * 256 * (c - 24 * 20) - delta
    first -= (2 * (2 * comb(27, 2) + 27 * 26)).bit_length()
    second -= (4 * comb(43, 23)).bit_length()
    assert first >= 4596 and second >= 14290
    assert first < 32768 and second < 32768
    print("deletion and unused-column margins", first, second)


def hidden_columns():
    start = 128 * 2048
    flags = []

    def put(words, known):
        flags.extend([known] * words)

    put(256 * 11, True)
    put(2048 * 11, False)
    put(8 * 256 * 11, True)
    put(256 * 11, False)
    for width in (128, 64):
        put(32 * (2048 if width == 128 else 128), width == 128)
        put(32 * (256 if width == 128 else 128), False)
        put(2 * width * 11, False)
    assert 28032 * 2048 + len(flags) == 57546368
    assert 66 * 2048 < len(flags) <= 67 * 2048
    return {(i + start) // 2048 for i, known in enumerate(flags) if not known}


def check_last():
    hidden = hidden_columns()
    assert hidden == set(range(129, 141)) | {151, 152} | set(range(184, 195))
    p = 2 * 2047 + 5 * 511 + 255
    assert p == 6904
    loss = Fraction()
    for a in range(10):
        held = {64 * a + k for k in range(53)}
        unused = set(range(224, 256)) if a < 3 else set()
        assert not (hidden | held) & unused
        windows = set(range(16, 216)) - held - hidden
        assert not (windows | unused) & {218, 219}
        retained = min(
            sum(82 + j // 8 != deleted for j in windows) for deleted in range(82, 109)
        )
        w = 110 - 21 * bool(unused)
        gap = retained - w
        assert gap >= 25
        step = 32 * gap - 64
        margin = step * (RANK + 1) - 4 * p
        assert margin >= 352
        loss += Fraction(2, 2**margin) / (1 - Fraction(1, 2**step))
        print("block 29", a, len(windows), retained, w, gap, margin)
    assert loss < Fraction(1, 2**347)
    assert 2 * RANK < 256 and 128 + 3 * RANK - 255 == -16
    assert Fraction(1, 2 * Q**8) < Fraction(1, 2**256)
    assert 128 + 3 * 61 >= 255
    assert 32 * 23 * RANK - 4 * p < 0


def check_total():
    assert 20 * Q**64 * 33 ** (2 * 1024) * 2**19450 < Q**1024
    terms = [
        (24, 19450),
        (5, 382),
        (40, 129),
        (40, 130),
        (1, 128),
        (2, 2100),
        (1, 4596),
        (1, 14290),
        (1, 347),
        (10, 256),
    ]
    loss = sum(Fraction(n, 2**b) for n, b in terms)
    assert Fraction(251, 250) * loss < Fraction(1, 2**123)
    assert Fraction(1009, 1000) * loss < Fraction(1, 2**123)
    print("selected comparison cost below 2^-123")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check_response()
    check_fifteen()
    check_rows()
    check_last()
    check_total()
