from band import span
from extraction import q

assert __debug__


def verify():
    assert q**2048 > 2**65535 and q**1024 > 2**32767
    assert (31**256) * (61**768) < 2**5824
    for p in range(1, 10):
        n = 5 + p
        both = 128 * 32 + 8192 * n
        one = 64 * 32 + 8192 * 2 + 5824 * (2 * n - 4)
        net = (p + 1) * 32767 - max(both, one)
        print(p, n, both, one, net)
        assert net >= 510
        n = p + 1
        assert (
            32767 * p
            - max(128 * 32 + 8192 * n, 64 * 32 + 8192 * 2 + 5824 * (2 * n - 4))
            > 10000
        )
    assert 30 < 2**5
    assert 2 ** (8 * 2048) < q**768
    assert 2**65536 < 2 * q**2048
    for b in range(24, 29):
        start = 4 + 8 * (b - 16)
        ts = list(range(start, start + 9))
        for g in span(ts):
            lengths = [
                len(
                    set(range(256 * t - 16768, 256 * (t + 1) - 16768))
                    & set(range(11 * g, 11 * g + 11))
                )
                for t in ts
            ]
            if max(lengths) < 2:
                print("edge", b, g, lengths)
                assert (
                    b == 28
                    and lengths == [1] + 8 * [0]
                    and 256 * start - 16768 == 11 * g + 10
                )
            if sum(lengths) == 11:
                assert max(lengths) >= 6


if __name__ == "__main__":
    verify()
