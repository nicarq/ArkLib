import os
import random
import shutil
import subprocess
import sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import ceil, prod
from pathlib import Path
from tempfile import TemporaryDirectory

from judge import HERE, PIN, ROOT, digest, environment

sys.path.insert(0, str(HERE.parent / "pairedlanes"))
import readings
import totals_mean as prices


def events(draws):
    a, b, *_ = draws
    groups = [x % 16 for x in draws]
    even, odd = ([x for x in draws if x // 16 % 2 == side] for side in (0, 1))
    split = len(odd) == 2
    return (
        2 - int(a % 4 == 0),
        a // 16 % 2,
        prod(2 - int(x % 4 == 0) for x in draws),
        (a - b) % 16 == 8 and a // 16 % 2 == b // 16 % 2,
        split and all((x - y) % 16 == 8 for x, y in (even, odd)),
        len(set(draws)) < 4 or max(Counter(groups).values()) >= 3,
        len(set(draws)) <= 2,
        split,
    )


def representatives(prefix=(), multiplicity=1):
    if len(prefix) == 4:
        yield prefix, multiplicity
        return
    used = {x % 8 for x in prefix}
    for pairs in ((0, 4), (1, 2, 3, 5, 6, 7)):
        unseen = [x for x in pairs if x not in used]
        choices = [(x, 1) for x in pairs if x in used]
        if unseen:
            choices.append((unseen[0], 2 * len(unseen)))
        for pair, factor in choices:
            for group in (pair, pair + 8) if pair in used else (pair,):
                for parity in range(2):
                    labels = range(group + 16 * parity, 128, 32)
                    fresh = [x for x in labels if x not in prefix]
                    slots = [(x, 1) for x in labels if x in prefix]
                    if fresh:
                        slots.append((fresh[0], len(fresh)))
                    for pos, copies in slots:
                        yield from representatives(
                            prefix + (pos,), multiplicity * factor * copies
                        )


def inspect_cases(rng):
    yield from ((i, j, 112, 127) for i, j in product(range(128), repeat=2))
    for case in [
        (0, 8, 16, 24),
        (127, 119, 111, 103),
        (0, 7, 16, 24),
        (0, 8, 16, 25),
        (0, 16, 32, 1),
        (0, 16, 32, 48),
        (0, 1, 16, 17),
        (0, 0, 127, 127),
        (127,) * 4,
        (0, 0, 0, 1),
        (0, 0, 1, 2),
        (1, 2, 3, 4),
        (0, 8, 32, 40),
    ]:
        yield from sorted(set(permutations(case)))
    for _ in range(4096):
        yield tuple(rng.choices(range(128), k=4))
    for _ in range(4096):
        yield tuple(rng.choices(rng.sample(range(128), 3), k=4))


def occupancy():
    coefficients = [1, 0, 0, 0, 0]
    for i in range(16):
        w = 1 if i % 4 == 0 else 2
        coefficients = [
            sum(
                coefficients[k - i] * x
                for i, x in enumerate((1, 8 * w, 28 * w * w))
                if i <= k
            )
            for k in range(5)
        ]
    weights = [1] * 32 + [2] * 96
    few = sum(w**4 for w in weights) + sum(
        (x + y) ** 4 - x**4 - y**4 for x, y in combinations(weights, 2)
    )
    return 224**4 - 24 * coefficients[4], few


def charge(e, m, f, s):
    triple = F(16**3, 2 * 18000000) + F(1, prices.CAPS[1])
    pairs = F(86**2, 18000000) + F(2, prices.CAPS[0])
    return (
        e
        + prices.ALT * m
        + (prices.SMALL - prices.ALT) * f
        + triple * (224**4 - s)
        + pairs * s
    ) / 224**4


def compare(work):
    def run(*args, data=None):
        return subprocess.run(
            args,
            cwd=work,
            env=environment(work),
            check=True,
            text=True,
            input=data,
            stdout=subprocess.PIPE,
        ).stdout

    assert digest((HERE / "Statement.lean").read_bytes()) == PIN
    shutil.copy(HERE / "Statement.lean", work)
    shutil.copy(HERE / "checks/Probe.lean", work)
    run(
        os.environ.get("CC", "cc"),
        "-O3",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-std=c11",
        HERE / "checks/enumerate.c",
        "-o",
        "enumerate",
    )
    seen, total, *counts = map(int, run("./enumerate").split())
    assert (seen, total) == (128**4, 224**4)
    readings.exceptional()
    assert counts == [F(507, 307328) * total, *occupancy(), 6 * 112**4]
    print("Enumerated tuples, total weight, four event weights", seen, total, *counts)
    rng = random.Random(20261221)
    cases = list(inspect_cases(rng))
    patterns = list(representatives())
    assert sum(n for _, n in patterns) == seen
    bound = ceil(10**9 * charge(*counts))
    bills = [(*counts, k) for k in (bound - 1, bound, 4000000)]
    bills.extend((*q, 4000000) for q in product([0, 1, total], repeat=4))
    bills.extend(tuple(rng.randrange(total + 1) for _ in range(5)) for _ in range(128))
    inputs = cases + [q for q, _ in patterns] + bills
    data = "".join(" ".join(map(str, q)) + "\n" for q in inputs)
    lean = ("lean", "-j2", "-DwarningAsError=true", "-DautoImplicit=false")
    run(*lean, "-o", "Statement.olean", "Statement.lean")
    run(*lean, "-o", "Probe.olean", "Probe.lean")
    run(ROOT / ".lake/build/bin/axiomsweep", "--root", "Probe", "--check")
    output = run(*lean, "--run", "Probe.lean", data=data).splitlines()
    results = []
    weighted = [0] * 5
    for i, (q, line) in enumerate(zip(inputs, output, strict=True)):
        got = tuple(map(int, line.split()))
        if len(q) == 4:
            want = events(q)
            if i >= len(cases):
                multiplicity = patterns[i - len(cases)][1]
                for j, flag in enumerate((1, *got[-4:])):
                    weighted[j] += multiplicity * got[2] * flag
        else:
            price = charge(*q[:4])
            want = price.numerator, price.denominator, price * 10**9 <= q[4]
            results.append(got[-1])
        assert got == want, (q, got, want)
    assert weighted == [total, *counts] and results[:3] == [0, 1, 1]
    print(
        "Lean agrees on fresh cases, representatives and prices",
        len(cases),
        len(patterns),
        len(bills),
    )
    print("Exact ppb and least integer ceiling", 10**9 * charge(*counts), bound)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions.")
    with TemporaryDirectory() as tmp:
        compare(Path(tmp))
