from fractions import Fraction
from math import ceil, comb
from pathlib import Path
from tempfile import TemporaryDirectory

from joint_gate import _layout
from residual_tape import _trace
from shared import _read

assert __debug__


def _taps(total):
    def cutoff(k):
        p = Fraction(comb(128, 31), 2**98)**30
        p *= (1 - Fraction((k - 1) * total, k * 3840))**930
        b = 0
        while b < 930 and p <= Fraction(1, 2**188):
            b += 1
            p *= k
        return b

    return max(cutoff(k) for k in range(2, 17))


def _gap(b):
    f = 32 * Fraction(924, 1000)**b + 8 * Fraction(708, 1000)**b + 2 * (b == 0)
    return 13930 - ceil(896 * f)


def _counts(x):
    assert len(x) == 30 * 1024 * 128
    return [
        sum(v % 2 for j in range(t * 128, len(x), 1024 * 128) for v in x[j:j+128])
        for t in range(1024)
    ]


def _check():
    costs = ((1, 168), (65 * 44, 40958), (1, 320), (229, 181),
             (512, 178), (9, 174), (2**17, 188), (36, 177))
    assert sum(Fraction(n, 2**k) for n, k in costs) < Fraction(1, 2**167)
    for total, expected in ((768, 7533), (900, 11978), (1024, 13420), (1461, 13928)):
        b = _taps(total)
        print("odd count, forced taps, gap", total, b, _gap(b), flush=True)
        assert _gap(b) == expected
    with TemporaryDirectory() as folder:
        work = Path(folder)
        _trace(work)
        first = _counts(_read(work / "prefix.i8", "b"))
    with TemporaryDirectory() as folder:
        dense = _counts(_layout(Path(folder)))
    for counts, bounds in ((first, (1461, 1811)), (dense, (0, 67))):
        print("range of odd counts", min(counts), max(counts))
        assert (min(counts), max(counts)) == bounds
    assert _taps(67) == 0


if __name__ == "__main__":
    _check()
