"""Reprice one L3 column when its T2 image cells follow the reference law.

Run in a directory staged by slices/reconstruct.sh that also holds inputs.json
and the six .second files. Needs numpy. Floating point: a measurement, not a certificate.
"""
import json
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "directl3"))
from direct import N, UNIT, abscissae, certificates  # noqa: E402
from marginal import LEVELS, allowance  # noqa: E402

KS = (3, 4, 5, 6, 8, 10, 14)
VARIANCE = 12714
CENTERS = np.arange(38000, 60001, 50)
BUFFERS = np.arange(0, 8001, 250)
PRICES = np.array(LEVELS, dtype=float)
PENALTY = {k: np.array(abscissae(k), dtype=float) for k in KS}
BASES = sorted({allowance(j) for j in range(N)})


def cell_law():
    digit = np.zeros(65)
    for d in range(-8, 8):
        digit[d * d] += 1 / 16
    double = np.zeros(129)
    double[::2] = digit

    def power(p, n):
        out = np.array([1.0])
        for _ in range(n):
            out = np.convolve(out, p)
        return out

    law = np.convolve(power(digit, 32), power(double, 96))
    assert abs(law.sum() - 1) < 1e-12 and len(law) == 14337
    return law


def buffered_lines(base):
    """fixed[i, t] and rate[i, t, k] for center i and buffer t.

    Energies up to center+buffer+50 pay max(base, C(center+buffer+50)).
    Larger energies pay the excess through rate times the penalty of their gap,
    as in directl3/marginal.md with the first interval widened by the buffer.
    """
    fixed = np.zeros((len(CENTERS), len(BUFFERS)))
    rate = np.zeros((len(CENTERS), len(BUFFERS), len(KS)))
    for i, e in enumerate(CENTERS):
        prices = PRICES[e // 50 + 1:]
        for t, buffer in enumerate(BUFFERS):
            s = buffer // 50
            top = max(prices[s], base)
            fixed[i, t] = top - base
            tail = prices[s + 1:] - top
            for q, k in enumerate(KS):
                rate[i, t, q] = np.max(tail / PENALTY[k][s + 1:s + 1 + len(tail)])
    return fixed, rate


def charge_curve(lines, base, width, buffered):
    fixed, rate = lines
    moment = np.array([UNIT * VARIANCE + k * width**4 for k in KS], dtype=float)
    total = fixed[:, :, None] + rate * moment
    if not buffered:
        total = total[:, :1, :]
    return np.minimum(total.min(axis=(1, 2)), N * UNIT - base) / UNIT


def charge(curve, base, centers):
    index = np.ceil((centers - CENTERS[0]) / 50).astype(int).clip(0)
    full = (N * UNIT - base) / UNIT
    return np.where(index < len(curve), curve[index.clip(max=len(curve) - 1)], full)


def main():
    law = cell_law()
    support = np.arange(len(law))
    mean = float(law @ support)
    print(f"reference cell mean {mean:.1f} sd {float(np.sqrt(law @ (support - mean) ** 2)):.1f}")
    sums = {4: np.convolve(np.convolve(law, law), np.convolve(law, law))}
    sums[5] = np.convolve(sums[4], law)
    lines = {base: buffered_lines(base) for base in BASES}
    data = json.loads(Path("inputs.json").read_text())
    print("charges in ppb of the price unit, limit 1498000")
    print("prefix plain_actual plain_independent plain_comonotone "
          "buffered_actual buffered_independent buffered_comonotone")
    for name, (cells, rows) in data.items():
        widths = {j: w for j, _, w in certificates(name, cells, rows)}
        report = []
        for buffered in (False, True):
            totals = np.zeros(3)
            for j, u, _v, _w in rows:
                base = allowance(j)
                curve = charge_curve(lines[base], base, widths[j], buffered)
                own = cells[(j - 3312) % 512::512]
                shift = u - 224
                same = sums[len(own)]
                totals[0] += charge(curve, base, np.array([shift + sum(own)]))[0]
                totals[1] += same @ charge(curve, base, shift + np.arange(len(same)))
                totals[2] += law @ charge(curve, base, shift + len(own) * support)
            report += [int(round(t / N * 1e9)) for t in totals]
        print(name, *report)
    base = BASES[0]
    plain = charge_curve(lines[base], base, 1291, False)
    wide = charge_curve(lines[base], base, 1291, True)
    print("allowance", base / UNIT, "width 1291: center plain buffered")
    for e in (45000, 47000, 48000, 48500, 49000, 50000, 52000, 55000):
        i = (e - CENTERS[0]) // 50
        print(e, f"{plain[i]:.5f} {wide[i]:.5f}")


if __name__ == "__main__":
    main()
