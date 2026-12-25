"""Rows that read g_k, at the paper's eta = 0.00091 and at eta = 0 (exact filter, g_k = 1 - 2^-79).

Uses annulus/loss.py for the formulas.  Floating point: a sensitivity table, not a certificate.
"""
import math
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "annulus"))
import loss


def detail(eta, theta5):
    g = lambda k: (1 - 2.0 ** -79) * (1 - eta) ** k
    r = loss.rows(eta, theta5)
    return {
        "1-g8": 1 - g(8), "1-g7": 1 - g(7), "1-g5": 1 - g(5),
        "a4": r["a4"], "rbar4": r["rbar"], "x5": r["x5"], "p5min": r["p5"],
        "T4ex": math.exp(-4096 * (r["a4"] - loss.EPS4)),
        "T5in_E": r["rbar"] * loss.TAIL5,
        "T5in_S": (r["rbar"] * loss.EVEN + loss.ODD) / theta5,
        "T5ex": math.exp(-4096 * r["p5"]),
        "TTin": loss.TAILT / r["p5"],
        "TTex": math.exp(-4096 * g(5) * (1 - 31 * loss.XT / loss.CAPT)),
        "B": r["B"],
    }


if __name__ == "__main__":
    best0 = loss.best(0.0)[1]
    cols = [("paper eta=0.00091, theta5 paper", detail(0.00091, loss.THETA5)),
            ("exact eta=0, theta5 paper", detail(0.0, loss.THETA5)),
            (f"exact eta=0, theta5={best0}", detail(0.0, best0))]
    for name, _ in cols:
        print(name)
    for key in cols[0][1]:
        print(f"{key:8}", *(f"{c[key]:.12g}".rjust(20) for _, c in cols))
