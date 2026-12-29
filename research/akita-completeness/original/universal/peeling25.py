from fractions import Fraction

assert __debug__
for t in range(66, 109):
    for j in range(4, 254):
        lo = 8 * (256 * t + j - 16768)
        assert 8 * (256 * t - 16768) <= 11 * (lo // 11)
        assert 11 * ((lo + 7) // 11 + 1) <= 8 * (256 * (t + 1) - 16768)
        assert 0 <= lo and lo + 8 <= 8 * 11 * 1024
Q = [612 + j - 8 * (55 if 612 + j < 656 else 82) for j in range(64)]
assert Q == list(range(172, 216)) + list(range(20))
H = {(8 * 25 + 240 * i + a) // 16 for i in range(2) for a in range(8)}
assert H == {12, 27}
for h, n in [(4, 59), (20, 55), (32, 54)]:
    J = set(range(h, 256)) - H
    slots = J & set(range(254))
    m = 1 + int(h < 20)
    d = (
        2 * 2048
        + 2 * 511
        + 2047
        + 116 * 128
        + (4 - m) * 511
        + 510 * int(h < 32)
        + (2 if h == 4 else 1 if h == 20 else 0) * 128
    )
    gap = 2 * 1024 * (len(slots) - max(22 + 5, 42) - 65 - 64) - 32 * (
        1024 + 512 + 511 * m
    )
    assert gap >= 38000
    for s in (1, 2):
        net = (8 // s) * (512 * s * n - d) - 32 * (384 + 64 * s + 511 * m)
        assert net >= 512
        print(h, n, d, s, net)
    caps = []
    for b in range(4):
        B = J & set(range(64 * b, 64 * b + 64))
        caps.append(2 * len(B) - n)
        shifts = {u - 64 * b - j for j, u in enumerate(Q) if u in B}
        assert len(shifts) <= 1 and 0 not in shifts
    assert set(range(20, 128)) - H <= J - set(Q) or h == 32
    print("loss caps", caps)
assert Fraction(1, 2**175) + Fraction(1, 2**182) + Fraction(1, 2**737) + Fraction(
    2**24, 2**512
) < Fraction(1, 2**174)
