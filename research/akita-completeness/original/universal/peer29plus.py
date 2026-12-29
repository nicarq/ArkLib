from fractions import Fraction

assert __debug__
q = 2**32 - 99
pure = Fraction(1, 2**1136) + 2 * 2 ** (14 * 256) * Fraction(2, q) ** 256
defect = Fraction(2 ** (49408 + 256), q**1562 - 1)
rank = 2048 - 1562 + 1
row = 2 * Fraction(2 ** (512 * 29), q**rank)
zero = 11 * Fraction(5 * 8**9, q) ** 256
assert pure + defect + row + zero < Fraction(1, 2**210)
assert 8 * 6144 + 256 == 49408
assert 6 * 256 <= 13 * 256
candidates = {}
for i in range(1024):
    opening = set(range(11 * i, 11 * i + 11))
    if opening.isdisjoint(range(2048 + 8 * 128, 2048 + 8 * 195)):
        continue
    for t in range(69, 102, 8):
        start = 16768 + 11 * i - 256 * t
        raw = set(range(start, start + 11)) & set(range(256))
        if raw and raw <= set(range(128, 195)):
            candidates[i] = (t, raw)
assert set(candidates) == set(range(280, 285))
for i, (t, raw) in candidates.items():
    assert t == 77 and i // 128 == 2
    if i >= 282:
        assert not raw.isdisjoint(range(153, 184))
    else:
        j = {280: 141, 281: 147}[i]
        assert j in raw
        slot = set(range((j - 128) * 2048, (j - 127) * 2048))
        high = 2816 + 22528
        assert slot <= set(range(high, high + 2816 * 8))
        assert slot.isdisjoint(range(high + 2816 * 2, high + 2816 * 3))
print("unconditional last row for repeated and single active inputs")
