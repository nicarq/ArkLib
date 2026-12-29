"""Reproduce quantitative tests for the fp32 direct schedule and the proposed methods."""

import sys
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from math import comb
from pathlib import Path

STUDY = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
sys.path.insert(0, str(STUDY / "witness"))
from history import levels

PIN = "aacc57cdf587d2b8ef34673291e7fbfa98fc08eddaccec267e761e3e0a2d981b"
SETUP_WORDS = 2_560 * 2_048
TARGET = Q(1, 2**128)


@cache
def exp_bounds(x):
    if x < 0:
        lo, hi = exp_bounds(-x)
        return 1 / hi, 1 / lo
    steps = max(1, int(x) + 1)
    z = Q(x, steps)
    term = total = Q(1)
    for i in range(1, 24):
        term *= z / i
        total += term
    return total**steps, (total + 2 * term * z / 24) ** steps


def schmidt_bound(m):
    return tuple(4 * m * x for x in exp_bounds(1 - Q(m, 2)))


def central_moment(order, variance, maximum):
    moments = [1, 0]
    for k in range(2, order + 1):
        moments.append(
            variance
            * sum(
                comb(k - 1, r - 1) * maximum ** (r - 2) * moments[k - r]
                for r in range(2, k + 1)
            )
        )
    return moments


def first_sufficient(moments, gap, target):
    return next(
        (
            k
            for k in range(2, len(moments), 2)
            if moments[k] * gap.denominator**k * target.denominator
            <= gap.numerator**k * target.numerator
        ),
        None,
    )


def best_even(moments, gap):
    return min((Q(moments[k], gap**k), k) for k in range(0, len(moments), 2))


def thresholds():
    assert (
        sha256((STUDY / "witness/input/fp32_dense.aks").read_bytes()).hexdigest() == PIN
    )
    assert all(schmidt_bound(i)[0] > TARGET for i in range(1, 193))
    assert schmidt_bound(193)[1] < TARGET
    print("First m at 2^-128 is 193, requiring k >= 386")
    print("The model means and the order of independence below are hypotheses.")
    print(
        "stage   factor       mean        gap    m    k       SSS    k(1/250)  k(2^-128)  best bits*"
    )
    for step, limit, expected_m, expected_k in zip(
        levels(), (512, 2048, 2048), (36, 17, 13), (54, 82, 108), strict=True
    ):
        mu = step.model_energy
        moments = central_moment(256, mu * limit // 4, limit)
        for factor in (Q(1), Q(39, 40)):
            gap = factor * step.cap / 31 - mu
            gamma = gap / mu
            m = int(gap**2 / (4 * mu * limit))
            assert 0 < gamma <= 1 and 2 * m < step.live * 128
            k = first_sufficient(moments, gap, TARGET)
            k8 = first_sufficient(moments, gap, Q(1, 250))
            if factor == 1:
                assert (m, k) == (expected_m, expected_k)
            best, _ = best_even(moments, gap)
            bits = (best.denominator // best.numerator).bit_length() - 1
            print(
                f"{step.name:5}  {float(factor):6.3f}  {mu:9}  {float(gap):9.1f}  {m:3}  {2 * m:3}"
                f"  {float(schmidt_bound(m)[1]):8.4g}  {k8!s:>9}  {k!s:>9}  {bits:>10}"
            )
    print(
        "* For even orders up to 256 under V <= mean·limit/4. Bit counts rounded down."
    )


def sensitivity():
    with localcontext() as ctx:
        ctx.prec = 50
        log_inv = 128 * Decimal(2).ln()
        kappa = 1 / (2 * (1 - (-Decimal("0.5")).exp()))
        bblm = (4 * kappa * Decimal(1).exp() * log_inv).sqrt()
        warnke = (2 * log_inv).sqrt()
        print("Optimistic sensitivity budgets for 2^-128, rounded displays only.")
        print("stage  sqrt(E V+)  RMS per word   sqrt(sum Warnke^2)  RMS per word")
        for step in levels():
            gap = Decimal(step.cap) / 31 - step.model_energy
            n = Decimal(SETUP_WORDS).sqrt()
            print(
                f"{step.name:5}  {gap / bblm:10.2f}  {gap / bblm / n:12.3f}  "
                f"{gap / warnke:19.2f}  {gap / warnke / n:12.3f}"
            )
        print(
            "The RMS figures omit all other randomness and assume the entire gap is available."
        )


def controls():
    assert central_moment(6, 5, 3) == [1, 0, 5, 15, 120, 885, 7905]
    assert first_sufficient([1, 0, 10], Q(5), Q(2, 5)) == 2
    assert first_sufficient([1, 0, 11], Q(5), Q(2, 5)) is None
    assert exp_bounds(Q(0)) == (1, 1)
    assert exp_bounds(1)[0] > Q(27, 10) and exp_bounds(1)[1] < Q(28, 10)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    controls()
    thresholds()
    sensitivity()
