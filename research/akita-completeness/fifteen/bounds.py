from fractions import Fraction as F
from functools import cache
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"overlap"))
from partitions import groups, OPEN
from marginals import parts, POWER
from budget_check import Q, IMAGE, CUTOFF, MASS, square_cdf, per_trillion, columns
sys.path.insert(0, str(ROOT/"frequency"))
from verify import tail

TRANSFER = F(1009, 1000)


@cache
def list_risk(rows, m, c, entropy, bits):
    both = Q**128 << (4*(1024*m+c))
    single = (2*Q**64) << (8*(512*m+c))
    return F((rows*(both+single)) << bits, Q**entropy)


def ranks():
    assert Q == 2**32-99
    assert 9*(2*256-1) == 4599 and 4599+2047 == 6646
    worst = F()
    for c, margin in ((4599, 10), (6646, 14)):
        for a, bits, penalty in ((0, 0, 0), (255, 8192, 2)):
            rows = 1 if a else 9
            bound = F()
            for e in range(1, 11):
                m = 8*e-margin-penalty
                if m < 0:
                    continue
                risk = list_risk(rows, m, c+a, 1024*e, bits)
                assert list_risk(rows, m+1, c+a, 1024*e, bits) > 1
                bound = max(risk, bound)
            exponent = 78 if a else 2100
            assert bound < F(1, 2**exponent)
            if a:
                worst = max(bound, worst)
            print("ordinary", c, "bits", bits, "margin", margin+penalty, "below 2^-"+str(exponent))
    assert list_risk(1, 0, 511, 256, 0) < F(1, 2**2051)
    assert list_risk(1, 0, 511, 191, 0) > F(1, 2**10)
    free = 10*F(1, Q**256)
    blocked = 10*list_risk(1, 0, 511, 256, 0)
    failure = max(worst+F(1, 2**2100), free+blocked)+F(1, 2**128)
    assert failure < F(1, 2**78)
    print("exception before selection below 2^-78")
    return failure


def account(failure):
    assert columns(15) == list(range(416, 496))
    all_rows = list(parts())
    known = [(b, n, w, r, fee) for b, _, n, w, r, fee in all_rows]
    assert all(not covered for b, covered, *_ in all_rows if b == 15)
    one = 1-F(square_cdf(1)[IMAGE+CUTOFF], MASS)
    density = F(Q, Q-99*1280)
    print("plan, weight, added loss per trillion, covered images, remaining groups")
    for mode in ("general", "tail", "two", "one"):
        rows = known if mode == "general" else list(groups(mode))
        row, = [row for row in rows if row[0] == 15]
        assert row == (15, 10, 0, 16, 3577541051) and POWER == 13
        share = F(1, row[3])/sum(F(1, r) for _, _, _, r, _ in rows)
        risk = TRANSFER*(failure+density*(80*one+share/2**POWER))
        if mode == "general":
            covered = sum(n for b, flag, n, *_ in all_rows if flag or b == 15)
            missing = {b for b, flag, *_ in all_rows if not flag and b != 15}
            assert covered == 136 and missing == {*range(12), 14, *range(23, 30)}
        else:
            missing = OPEN-{15}
            covered = sum(n for b, n, *_ in rows if b not in missing)
            assert covered == (241 if mode == "one" else 250) and missing == {6, 7, 8, 9, 29}
        print(mode, share, per_trillion(risk), covered, len(missing))
        old, new = (61, 64) if mode == "general" else (110, 114)
        assert F(old, 10**6)+risk < F(new, 10**6)
    energy = tail(10, 427000, 207, 95)
    assert F(1, 2**90)+TRANSFER*(failure+energy) < F(1, 2**77)
    assert 5531000+427000 == 5958000
    print("136 images above 5958000 jointly with reach and eligibility below 2^-77")


if __name__ == "__main__":
    account(ranks())
