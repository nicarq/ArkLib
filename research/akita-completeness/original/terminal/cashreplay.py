from hashlib import sha256
from itertools import groupby
from math import exp
from pathlib import Path
from statistics import correlation, mean

assert __debug__


def read():
    data = Path(__file__).with_suffix(".txt").read_bytes()
    assert (
        sha256(data).hexdigest()
        == "32c7c37f336a80ac17079b3395f0b744ba4960d96b848bb3cc08c1b5dd23b9e0"
    )
    for line in data.decode().splitlines():
        a = line.split()
        assert len(a) == 24 and a[2] != "fail"
        if int(a[1]) == 0:
            continue
        mh, ot, op, W, fixed, K, mu, f, D, F2, v, ell = map(float, a[2:14])
        assert mu >= f and f < 8
        S = 0.025 * max(0, D - 1350) + 0.0022 * max(0, F2 - 2200)
        J = S + 3 * (mu - 23.2 - ell) + 6.75 * v
        score = min(exp(104), exp(S) + exp(3 * J - 10) / 3)
        yield a[0], int(a[1]), score, mu, ell, (mh, ot, op, W, fixed, K)


rows = list(read())
assert len(rows) == 2240
means = {}
for name, block in groupby(rows, key=lambda r: r[0]):
    draws = list(block)
    assert [r[1] for r in draws] == list(range(1, 81)) and name not in means
    means[name] = mean(r[2] for r in draws)
assert len(means) == 28
scores = [r[2] for r in rows]
corr = correlation([r[3] for r in rows], [r[4] for r in rows])
failures = [
    sum(r[5][i] > t for r in rows)
    for i, t in enumerate((5070000, 300, 105, 712, 5, 23.55))
]
print(
    "means",
    mean(scores),
    min(means.values()),
    max(means.values()),
    "maximum",
    max(scores),
)
print("correlation", corr, "threshold exceedances", failures)
assert (
    round(mean(scores), 3) == 2.338
    and 161.16 < max(scores) < 161.164
    and max(means.values()) < 7.848
)
assert round(corr, 3) == 0.903 and failures == [205, 0, 0, 71, 7, 273]
