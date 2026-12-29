from contextlib import contextmanager

import maskshare as trace
import sharedpoint as free
from activity import F, cov, ex, scores

assert __debug__
trials = {
    (0, 20): (
        110,
        [
            (60, 70, 25, 6),
            (62, 62, 37, 73),
            (84, 64, 59, 75),
            (158, 68, 73, 77),
            (215, 90, 105, 78),
        ],
    ),
    (0, 35): (
        110,
        [
            (75, 80, 45, 9),
            (137, 82, 37, 65),
            (184, 79, 69, 70),
            (258, 98, 98, 71),
            (330, 145, 125, 71),
        ],
    ),
    (0, 50): (
        135,
        [
            (100, 85, 45, 6),
            (162, 67, 57, 66),
            (174, 84, 69, 67),
            (248, 108, 103, 68),
            (330, 175, 150, 65),
        ],
    ),
    (0, 60): (
        135,
        [
            (110, 85, 55, 14),
            (152, 82, 67, 62),
            (184, 104, 89, 62),
            (228, 163, 113, 59),
            (320, 220, 180, 58),
        ],
    ),
    (0, 65): (
        135,
        [
            (115, 90, 55, 19),
            (157, 87, 77, 59),
            (174, 129, 89, 57),
            (253, 173, 148, 59),
            (280, 205, 170, 58),
        ],
    ),
    (1, 20): (
        110,
        [
            (60, 90, 25, 9),
            (97, 62, 37, 68),
            (124, 74, 49, 71),
            (158, 78, 78, 73),
            (220, 105, 105, 74),
        ],
    ),
    (1, 35): (
        110,
        [
            (95, 80, 45, 14),
            (162, 102, 37, 57),
            (179, 94, 69, 64),
            (253, 123, 98, 65),
            (335, 185, 130, 64),
        ],
    ),
    (1, 50): (
        135,
        [
            (105, 85, 50, 12),
            (147, 82, 67, 59),
            (174, 104, 69, 61),
            (248, 133, 118, 61),
            (335, 210, 170, 59),
        ],
    ),
    (1, 60): (
        135,
        [
            (120, 95, 60, 18),
            (147, 102, 77, 52),
            (169, 149, 89, 51),
            (253, 198, 148, 55),
            (265, 170, 160, 58),
        ],
    ),
    (1, 65): (
        135,
        [
            (120, 105, 65, 19),
            (147, 122, 82, 46),
            (199, 154, 109, 51),
            (258, 208, 168, 52),
            (235, 170, 150, 58),
        ],
    ),
}


@contextmanager
def periodic(module, v):
    old = module.cov, module.scores
    module.params.cache_clear()
    if module is trace:
        saved = module.trials
        module.trials = {(20, i, k): row for (i, k), row in trials.items()}
    try:
        module.cov = lambda w, L: cov(w, v)
        module.scores = lambda L: scores(v)
        yield
    finally:
        module.params.cache_clear()
        module.cov, module.scores = old
        if module is trace:
            module.trials = saved


def check():
    assert 8 * ex((F("26.47") - F("1.5") * 85) / 64) ** 64 * 2**142 < 1
    assert F(116) > 85
    assert F(15, 2) * F(255 + 240, 256) < F("14.51")
    with periodic(trace, F("3.2")):
        for n in range(20, 66):
            a, b = (trace.cost(20, i, n) for i in (0, 1))
            assert a < F("18.70") and (a + b) / 2 < F("20.39")
            print(n, float(a), float((a + b) / 2), flush=True)
    for u, v, limit in [("3", "4.8", "26.47"), ("2.6", "4.16", "20.64")]:
        with periodic(free, F(v)):
            for n in range(20, 66):
                T = 110 if v == "4.16" and n <= 40 else 135
                p = free.cost(F(u), T, n)
                assert p < F(limit)
                print(n, v, float(p), flush=True)


if __name__ == "__main__":
    check()
