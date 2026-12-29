import re
import sys
from itertools import combinations, pairwise
from math import comb, factorial, isqrt
from pathlib import Path


def build():
    scale = factorial(6)
    powers = [
        [
            sum(comb(j, m) * (2 * m - j) ** (2 * l) for m in range(j + 1))
            * 32
            * comb(2 * l, l)
            * scale
            // factorial(2 * l)
            for l in range(4)
        ]
        for j in range(33)
    ]
    rows = [[scale, 0, 0, 0]]
    for s in range(1, 33):
        row = []
        for k in range(4):
            total = sum(
                (-1) ** (s + 1 + i) * rows[i][l] * powers[s - i][k - l]
                for i in range(s)
                for l in range(k + 1)
            )
            value, rem = divmod(total, s * scale)
            assert rem == 0 and value >= 0
            row.append(value)
        rows.append(row)
    return rows, powers


def emit_rows(output_path):
    output = [
        "import ExactShell",
        "",
        "open AkitaFilter",
        "",
        "namespace AkitaOriginal.Stock.Incidence",
        "",
    ]
    for name, lines in zip(("tableA", "tableB"), build()):
        output += [
            f"def {name} : List (List ℕ) := [",
            ",\n".join("  " + str(r) for r in lines) + "]",
            "",
        ]
    output += ["end AkitaOriginal.Stock.Incidence", ""]
    output_path.write_text("\n".join(output))


C = list(
    map(
        int,
        re.findall(
            "-?[0-9]+",
            (Path(__file__).with_name("Roots.lean"))
            .read_text()
            .split("#[")[1]
            .split("]")[0],
        ),
    )
)
S = 2**48


def point(x, k):
    return sum(C[4 * (j + k) % 256] for j in x), sum(
        C[(64 - 4 * (j + k)) % 256] for j in x
    )


def reps():
    for a, b, c in combinations(range(1, 64), 3):
        x = 0, a, b, c
        if len({t % 32 for t in x}) < 4:
            continue
        if min(tuple(sorted((i - j) % 64 for i in x)) for j in x) != x:
            continue
        k = max(range(64), key=lambda j: point(x, j)[0])
        u, v = point(x, k)
        radius = isqrt((u * u + v * v) * 10**16) // S
        indices = sorted((j + k) % 64 for j in x)
        assert all(i < 64 for i in indices) and radius < 2**30
        yield (radius << 24) + sum(t << (6 * i) for i, t in enumerate(indices))


def pack(values, bits):
    return hex(sum(value << (i * bits) for i, value in enumerate(values)))


def emit_reps(output_path):
    rows = sorted(reps())
    assert len(rows) == 8990
    out = [
        "import RootTable",
        "",
        "namespace AkitaOriginal.Stock.Incidence",
        "",
        "def trigData : ℕ := " + pack([S + C[4 * j] for j in range(64)], 50),
        "",
        "private def chunk : ℕ → ℕ",
    ]
    out.extend(
        f"  | {i // 64} => {pack(rows[i : i + 64], 54)}"
        for i in range(0, len(rows), 64)
    )
    out += [
        "  | _ => 0",
        "",
        "def codeAt (i : ℕ) : ℕ := (chunk (i/64) >>> (i%64*54)) % 2^54",
        "",
        "end AkitaOriginal.Stock.Incidence",
        "",
    ]
    output_path.write_text("\n".join(out))


def emit_grid(output_path):

    rows = sorted(reps())
    n = len(rows)
    G = 10**8
    T = 10**5
    r = [row >> 24 for row in rows]
    x = [[row >> (6 * i) & 63 for i in range(4)] for row in rows]

    def price(i):
        u = 1299990000 - (r[i] + 2)
        v = 1230000000
        f = 6 * 27**3 * G**6 * (v**6 + u**6) * T // (u**6 * v**6) + 1
        g = f * G // (r[i] - 1) + 1
        s = 0
        p, q = point(x[i], 0)
        bins = [1, 2, 3, 4, 16, 64, 256, 1024, 4096, 8990]
        for k, b in pairwise(bins):
            if i + k >= n:
                continue
            if k < 4:
                gap = (
                    min(
                        max(abs(p - a), abs(q - b))
                        for a, b in (point(x[i + k], t) for t in (0, 1, 63))
                    )
                    * G
                    // S
                    - 1
                )
            else:
                gap = r[i + k] - r[i] - 3
            assert gap >= 700
            s += (b - k) * (G // gap + 1)
        return f, g, f * s

    data = list(map(price, range(n)))
    out = [
        "import ShellCheck",
        "",
        "namespace AkitaOriginal.Stock.Incidence.Cert",
        "",
        "set_option maxHeartbeats 0",
        "",
    ]

    def combine(i, j):
        f, g, b = map(sum, zip(*data[i:j]))
        args = f"{i} {j - i} {f} {g} {b}"
        if j - i <= 64:
            pf = f"checked_of {args} (by decide +kernel)"
        else:
            m = (i + j) // 2
            pf = f"Checked.append {combine(i, m)} {combine(m, j)}"
        name = f"grid{i}_{j}"
        out.append(f"theorem {name} : Checked {args} :=\n  {pf}\n")
        return name

    combine(0, n)
    out.extend(["end AkitaOriginal.Stock.Incidence.Cert", ""])
    output_path.write_text("\n".join(out))


if __name__ == "__main__":
    target = Path(sys.argv[1])
    {"ShellRows": emit_rows, "ShellReps": emit_reps, "ShellGrid": emit_grid}[
        target.stem
    ](target)
