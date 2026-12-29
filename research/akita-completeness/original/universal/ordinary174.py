from critical import charges
from rawface import CAPS, MAX_PLANE, ROWS, eta
from sorttile import HALF, tile
from spectralbill import UNIT, Q, scale, setup

assert __debug__
RESP = (*range(6), 10, 11)
FIXED = {
    i
    for i in range(300)
    if i // 10 in {12, 13, *range(16, 23)} or 23 <= i // 10 <= 28 and i % 10 >= 4
}
H, cost = setup(26, 11, 5, 12, 4, 4)
FEE = Q(21 * 150 * scale + 1200 * H, 26 * scale)


def score(e, triples, fourth, late):
    triples, fourth, late = map(set, (triples, fourth, late))
    assert len(e) == 5904
    assert len(triples) == 24 and len(fourth) == 5 and len(late) == 19
    assert all(len(set(range(r * 10, r * 10 + 10)) & triples) == 3 for r in RESP)
    assert not triples & fourth
    assert len({i // 10 for i in fourth} & set(RESP)) == 5
    assert all(
        len(late & set(range(r * 10, r * 10 + 4))) == 3 + int(r == 23)
        for r in range(23, 29)
    )
    primary = FIXED | triples
    secondary = fourth | late
    total = 0
    for z in range(64):
        group = set(range((z - 30) % 64, 300, 64))
        n = len(group & primary)
        assert 1 <= n <= 4
        opened = z in ROWS
        caps = ([CAPS] if opened else []) + [HALF] * len(group & secondary)
        base = [
            sum(e[j:3072:512])
            + 224 * (80 <= j < 272)
            + MAX_PLANE * (j < 240 and not opened)
            + sum(e[3312 + 8 * i + j % 8] for i in group - primary - secondary)
            for j in range(8 * z, 8 * z + 8)
        ]
        total += tile(cost, n, base, caps)
    return (FEE + Q(total, UNIT)) / 512


def verify():
    assert H == 107387904 and len(FIXED) == 126
    removal = Q(48, 2**150) + 2 * 5 * 12 * 255 * eta**64 * Q(1, 2**166)
    critical = sum(charges())
    assert Q(1, 2**14) + removal * 2**136 < Q(4, 1000)
    assert critical * 2**136 < Q(1, 80)
    total = Q(967, 1000) + Q(1, 80) + Q(1, 128) + Q(1, 2**14) + removal * 2**136
    assert total < Q(992, 1000)
    a = {10 * r + i for r in RESP for i in range(3)}
    b = {10 * r + 3 for r in (0, 1, 3, 4, 10)}
    c = {10 * r + i for r in range(23, 29) for i in range(3 + int(r == 23))}
    e = [0] * 5904
    v = score(e, a, b, c)
    assert v <= Q(39, 40)
    for i in FIXED | a | b | c:
        e[3312 + 8 * i : 3320 + 8 * i] = [MAX_PLANE] * 8
    e[3072:3312] = [MAX_PLANE] * 240
    assert score(e, a, b, c) == v
    print("174 erased images; scaled charge", float(total))


if __name__ == "__main__":
    verify()
