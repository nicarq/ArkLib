"""Width and centre of the middle digit after moving the first-harmonic centre by s.

directl3 uses harmonics/argument.md#moving-the-center only with s = 0. That section gives,
for B = A + s, s >= 0, and any gamma with E A <= -gamma,
    E B^2 <= v_A + s^2 - 2 s gamma,
    E B^4 <= q_A + s^4 - 4 s^3 gamma + 6 s^2 v_A - 4 s 844000 gamma,
and harmonics/joint.py `mixed` adds the low pair. The centre of the column drops by s.
`options(c, gamma)` returns (centre_shift, width) pairs for the menu of s values; with
gamma from exact one-row characters (characters.py) this is a proved bound.
"""
import sys
from pathlib import Path

ARCHIVE = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ARCHIVE/"harmonics")]
from joint import fourth, mixed, root4, up_sqrt  # noqa: E402

FRACTIONS = (0, 1, 2, 3, 4, 5, 6, 7, 8)  # s = gamma * f / 8


def options(c, gamma):
    low = [0]+c["low"]
    par = [0]+c["par"]
    row = [0]+c["harm"]
    vh, mh, n = c["high_var"], c["high_root"], c["opening_n"]
    out = [(0, c["w"])]
    seen = set()
    for f in FRACTIONS:
        s = gamma*f//8
        if s in seen:
            continue
        seen.add(s)
        try:
            vz, qz = mixed(low, par, row, gamma, s)
        except AssertionError:
            continue
        w = fourth((up_sqrt(vz)+up_sqrt(vh))**2, root4(qz)+mh, up_sqrt(vz), n)-n*n
        out.append((s, root4(w)))
    return out
