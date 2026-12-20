import re
from math import comb
from pathlib import Path

Q = 2**32 - 99


def thresholds():
    row = re.compile(r"^\| ([1-8]) \| (\d) \| (.*) \|$", re.MULTILINE)
    body = Path(__file__).with_name("wide29.md").read_text()
    result = {}
    for u, g0, tail in row.findall(body):
        pairs = [(int(d), int(g)) for d, g in re.findall(r"\((\d+),(\d)\)", tail)]
        assert int(u) not in result and pairs
        result[int(u)] = int(g0), pairs
    assert set(result) == set(range(1, 9))
    return result


def comparison_bits(dim, guesses, loss):
    count = 2 * comb(dim + 126, 127) * 16 ** (dim + 127) << guesses
    return 32 * (2048 - loss) - 1 - count.bit_length()


def check_thresholds():
    assert Q**2048 > 1 << (32 * 2048 - 1)
    for u, (g0, pairs) in thresholds().items():
        c = 2047 + 511 * (u + 1)
        v0 = comparison_bits(1024 * g0 + c + 5112, 16384, 0)
        assert v0 >= 96
        assert all(9 * (t // 9) <= t for t in range(c + 1))
        v = []
        for d, g in pairs:
            assert 9 <= d <= 27
            v.append(comparison_bits(1024 * g + c + 6650, 0, c // d))
        assert min(v) >= 96
        print("u", u, "cost", c, "margin bits", v0, *v)


def placement():
    a0 = set(range(53, 128)) | set(range(195, 216)) | set(range(224, 256))
    k = set(range(153, 180))
    assert len(k) == 27 and len(a0) == 128
    label = [(256 * 108 + c - 16768) // 11 for c in range(256)]
    assert any(label.count(i) == 11 for i in label)
    for a in range(10):
        z = 64 * a
        if a >= 4:
            assert z >= 256
            assert len({j // 11 for j in range(z, z + 4)}) <= 2
            continue
        h = set(range(z + 4, z + 12))
        source = set(range(z, z + 53))
        last = set(range(216, 224))
        c = set(range(32, 256)) - source - last
        assert not c & h and not last & h
        assert h <= source
        if a == 0:
            assert a0 | k <= c
            assert min(h) == 4 and max(h) < 16
        else:
            assert min(h) >= 32
        print("output", a, "strip", min(h), max(h), "correction columns", len(c))
    for j in k:
        t = j - 153
        offsets = [divmod(8 * (j - 152) - 6 + i, 8) for i in range(8)]
        assert offsets == [(t, i) for i in range(2, 8)] + [(t + 1, 0), (t + 1, 1)]
    assert 2047 + 5 * 511 + 2 * 255 == 5112
    assert 2047 + 5 * 511 + 2048 == 6650


def prices():
    assert 4**2048 * 8**20480 < 2 * Q**2048
    assert 4 * Q**256 * 2 ** (20480 + 20470) * 64**2048 < 8**20480
    assert (Q + 16 * 2**27) ** 256 << 106 < (2 * Q) ** 256
    assert 440 * (2 * ((Q + 7) // 8 + 2)) ** 256 << 502 < Q**256
    d = 2048 + 2047 + 4 * 511
    assert d == 6139
    high = 2 * (Q - 1) + 6 * (Q**128 * 16**d + 2 * Q**64 * 256 ** (d // 2))
    assert high << 3900 < (Q - 1) * Q**1024
    assert 251 * (3 + 54 + 4 * 2**10) < 250 * 2**16
    print("translation <2^-20470, one bit prediction <2^-106")
    print("five minor tests <2^-502, six high outputs <2^-3900")
    print("four half tests <4*2^-96, selected loss <2^-90")


if __name__ == "__main__":
    check_thresholds()
    placement()
    prices()
