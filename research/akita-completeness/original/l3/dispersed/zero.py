import sys
from math import ceil

from increments import SRC

sys.path[:0] = [
    str(SRC / x)
    for x in (
        "affine",
        "envelopes",
        "thirdloss",
        "pairgrid",
        "fewrows",
        "jointten",
        "eightrows",
        "population",
        "rotations",
        "bridge",
        "centered",
        "separate",
        "strips",
        "taper",
        "partials",
        "maskrank",
        "weighted",
    )
] + [str(SRC.parent / "selection")]
sys.modules.pop("colex", None)
import band_charges as bc
from band_charges import aggregate
from budget import whole
from third_price import add15
from weighted_list import exponent as savings


def ppb(pair):
    return tuple(ceil(x * 10**9) for x in pair)


def check():
    assert __debug__
    p14 = ppb(whole("whole", (3,) * 10))
    print("P14", p14)
    assert p14 == (2217250, 286326)
    for t in (0, 1):
        for n in (6646 + t * 1024, 6901 + t * 1024):
            margin = min(savings(n, p, 29) for p in range(n + 1))
            print("rank", n, margin)
            assert margin >= 69000
    p29 = ppb([4 * x for x in aggregate(29)])
    print("P29", p29)
    assert p29 == (36486480, 13858028)
    for t, z in enumerate(((150785782, 34244921), (169705544, 35305041))):
        bc.SHARED = 6646 + 1024 * t
        p15 = ppb(add15(False))
        print("P15", t, p15)
        assert p15 == z


if __name__ == "__main__":
    check()
