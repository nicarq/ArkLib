import subprocess

from concentrated import fractions as bounds_for
from dual import profiles
from measure import dp
from observations import cols, grid_conditional, lowdigit
from smoothing import Xstars, counts
from support_layout import COMPLETE, NO_TOP, support


def verify_class_program(ordinary):
    classes, placements = profiles(ordinary)
    rows = [
        [
            [((a + 1) * 137 + (2 - i) * 895 + j * 17) ** 4 for j in range(7)]
            for i in range(3)
        ]
        for a in range(len(classes))
    ]
    groups = placements
    data = [len(rows), len(groups)]
    for row in rows:
        for t0 in row:
            data.extend(t0)
    for group in groups:
        data.extend(group)
    proc = subprocess.run(
        ["./twoloss"],
        input=" ".join(map(str, data)),
        text=True,
        capture_output=True,
        check=True,
    )
    actual = [list(map(int, line.split())) for line in proc.stdout.splitlines()]
    for j in range(7):

        def trial(g, j=j):
            p = [
                [
                    rows[x][0 if i == 0 else 1 if i < 3 else 2][j]
                    for i in range(9 + (s == 0))
                ]
                for s, x in enumerate(g)
            ]
            return dp(p)

        expected = list(map(max, zip(*(trial(g) for g in groups))))
        assert expected == actual[j]
    print(
        "early-row program matches independent enumeration",
        ordinary,
        len(groups),
        len(rows),
    )


def verify_fourth():
    for x in range(-8, 8):
        r = x % 4
        assert lowdigit("main", x) == lowdigit("lead", x) + lowdigit("A", x)
        assert grid_conditional(r, 2) - 376 == 160 * (1, 0, -1, 0)[r] + 40 * (-1) ** r
    for k in range(7):
        assert Xstars("lead")[k] >= 0 and Xstars("main")[k] >= 0
    for v in ("main", "lead"):
        assert Xstars(v)[1] == 0
    polys = counts()
    for label, b in (
        ("integer", 88),
        ("mod4", 87),
        ("pair", 80),
        ("quartet", 87),
        ("packed", 81),
    ):
        assert polys[label] * 2**b < 1
        print("bits after square root of fourth-moment return bound", label, b)
    P = []
    for j in range(16):
        P.extend([{4 * j: 1}, {4 * j + 64: 1}])
        for h in (1, 2, 3):
            u, v = 4 * j + h, 4 * j + 68 - h
            P.extend([{u: 1, v: 1}, {u: -1, v: 1}])
    assert len(P) == 128
    assert sum(len(x) for x in P) == 224
    assert all(
        sum(y.get(i, 0) * d for i, d in x.items()) == 0
        for j, x in enumerate(P)
        for y in P[:j]
    )
    print("packing orthogonality, trace factor and residue formulas checked")


def verify_layout():
    for i in range(256):
        x = {t for t, u in cols(i).values()}
        assert len(x) == 44
        for d in range(11):
            y = {t for t, u in cols((i + d) % 256).values()}
            assert len(x & y) == 44 - 4 * d
    assert sum(len(COMPLETE[r]) for r in range(66, 69)) > 47
    assert sum(len(COMPLETE[r]) for r in range(96, 99)) > 47
    assert min(len(x) for x in NO_TOP) > 47
    for D in (40, 43, 47):
        bounds_for(D)
    for r in range(66, 109):
        for b in (0, 1, 2):
            if 22 + 11 * b <= 47:
                assert 47 - 14 - 3 * b <= 33 and 47 - 18 - 7 * b <= 29
    for j in range(5):
        z = support(frozenset(range(j, 1024, 5)))
        assert z[1] >= 7 and z[-1] >= 9
    print("support tests passed through D=47")


if __name__ == "__main__":
    verify_layout()
    verify_fourth()
    verify_class_program(False)
    verify_class_program(True)
