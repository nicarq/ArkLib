import itertools
from fractions import Fraction as F
from math import factorial
from pathlib import Path

from digits import spectrum

from support import D, Q, cos, moment, root, rs


def triangle(est, p):
    return min(m * p + b for m, b in est)


def low_mid():
    for z in range(-8, 8):
        assert z * z * D <= 32 * (D - cos(z * 32)[1])
    M = []
    for j in range(8):
        y = [max(0, spectrum.digits(z)[1] ** 2 - j * j) for z in range(256)]
        bound, v = moment(y, 32, 1536)
        tiny = F(1536, 256) + 2 * rs(1536) / 32 + F(1, 4)
        small = min(
            tiny,
            min(
                F(factorial(2 * r) * 1536**r, 2**r * factorial(r))
                * max(
                    F(h * h - j * j, (16 * h - 8) ** (2 * r)) for h in range(j + 1, 9)
                )
                for r in range(1, 9)
            ),
        )
        assert small < bound
        print("middle", j, "bound", float(bound), "max interval", v, v + 31)
        M.append((224 * j * j, 224 * bound))
    M.append((14336, 0))
    H = [(0, F(224 * (83776 + 3 * 54560), 126976))]
    for j in range(1, 8):
        H.append(
            (
                224 * j * j,
                224
                * min(
                    F(factorial(2 * r) * 54560**r, 2**r * factorial(r))
                    * max(
                        F(h * h - j * j, (256 * h - 136) ** (2 * r))
                        for h in range(j + 1, 9)
                    )
                    for r in range(1, 31)
                ),
            )
        )
    H.append((14336, 0))
    print("high bounds", *[round(float(b / 224), 4) for m, b in H])
    return {"L": [(0, 7168), (14336, 0)], "M": M, "H": H}


def e1_early():
    exc = F(11, Q**4)
    return [
        (
            224 * j * j,
            224
            * (
                F(2**32, 16 * Q) * sum(max(0, x * x - j * j) for x in range(-8, 8))
                + 64 * exc
            ),
        )
        for j in range(9)
    ]


def tangent(powers):
    lines = []
    for r, center, u in powers:
        for i in [1, 2, 4, 8, 16, 32, 128, 1024, 16384]:
            c = root(F(i), r, 10**7)
            lines.append((center + F(u * (r - 1), r) * c, F(u, r) / c ** (r - 1)))
    return lines


def clean(lines):
    p = {F(0), F(1)}
    for i, (a, b) in enumerate(lines):
        for c, d in lines[:i]:
            if a != c:
                z = F(d - b, a - c)
                if 0 < z < 1:
                    p.add(z)
    ans = []
    for q in sorted(p):
        v = triangle(lines, q)
        if len(ans) > 1:
            x, u = ans[-2]
            y, t = ans[-1]
            if (v - t) * (y - x) == (t - u) * (q - y):
                ans.pop()
        ans.append((q, v))
    return ans


def total():
    raw = low_mid()
    raw["E"] = e1_early() + [(14336, 0)]
    spec = {}
    for i in ("L", "M", "H", "E"):
        spec[i] = [(F(7766, 1000) * m, F(7766, 1000) * b) for m, b in raw[i]] + [
            (100230, 0)
        ]
    for i in ("T", "D"):
        raw[i] = tangent([(2, 4816, 397)]) + [(14336, 0), (0, 4817)]
        spec[i] = tangent([(2, 0, 6827)] + ([(8, 0, 9729)] if i == "T" else [])) + [
            (100230, 0)
        ]
    for i, v in zip(("F", "B", "Z"), (14336, 224, 0)):
        raw[i] = [(v, 0)]
        spec[i] = [(min(F(7766, 1000) * v, 100230), 0)]
    return raw, spec


if __name__ == "__main__":
    lines = total()
    import json

    outs = []
    for src in lines:
        out = {}
        for i, values in src.items():
            v = clean(values)
            assert v[0] == (0, 0)
            p = [
                (a, float(q), float((t - u) / (q - a)))
                for (a, u), (q, t) in itertools.pairwise(v)
            ]
            print(i, [(round(q, 5), round(s)) for _, q, s in p if q > 0.0001])
            out[i] = [[str(q), str(t)] for q, t in v]
        outs.append(out)
    Path("profiles.json").write_text(json.dumps(outs))
