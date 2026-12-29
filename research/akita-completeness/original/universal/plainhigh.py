import dshift
from nearjoint import p
from suffix import checkwindows, window
from together import colors, tile

assert __debug__


def verify():
    checkwindows()
    loss = {151, 152} | set(range(184, 195))
    margins = []
    for j, t in enumerate([65, 109, *range(66, 109)]):
        C = window(t) - loss
        assert min(C) >= 32
        m = len(C) - 65 - j
        assert m >= 26
        for s in (1, 2):
            margins.append(2 * (1024 * m * s - 2558) - 32768 * s)
    assert min(margins) == 15364
    assert 90 * 4 * p(min(margins)) < p(15355)
    assert 4 * (192 * 64 - 2558 - 4088 - 29 * 128) - 4096 == 3624
    cover = []
    for r in range(23, 30):
        hits = set(range(1024 * r, 1024 * (r + 1))) & set(range(24128, 29888))
        assert len(hits) == (192 if r == 29 else 448 if r == 23 else 1024)
        assert min(hits) % 16 == 0 and len(hits) % 16 == 0
        cover.extend(sorted(hits))
    assert cover == list(range(24128, 29888))
    assert 24128 == 15808 + 65 * 128 and 29888 == 15808 + 110 * 128
    dshift.high()
    high = p(1290) + p(15355) + 4 * p(178) + 2**35 * p(540)
    assert high < p(175)
    dshift.low()
    pairs = {(k, b) for k in range(7) for b in range(4) if colors[tile(29, b)] == k}
    assert pairs == {(j // 2, j) for j in range(4)}
    assert high + p(1290) + p(210) + p(7700) + p(2000) + 8 * p(178) + 2**33 * p(
        1000
    ) < p(174)
    print("high and residual marginals", min(margins))


if __name__ == "__main__":
    verify()
