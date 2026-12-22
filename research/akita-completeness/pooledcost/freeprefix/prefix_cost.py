from fractions import Fraction as F
from math import ceil

from allowance import norms
from choices import DELTA, EXCEPTION, RETRY
from coefficients import PALETTE
from column_law import weights
from groups import BASE, CELLS, REF, TARIFF, physical
from hinge import density, earlier, ev, whole_density
from payments import omitted
from schedule import LIMIT, PPB, hinges, interval

PROFILES = (
    (0, 1, 875, 480, 241899849410, 226449066387, 40823524235, 1039239940),
    (0, 1, 950, 382, 511120566043, 324451979991, 48497030970, 1676714497),
    (1, 1, 850, 521, 373172128196, 256699328111, 29938020790, 1046057649),
    (1, 1, 900, 445, 580796111909, 327846576866, 53922644222, 1360907618),
    (0, 0, 813, 602, 133105943047, 124433671924, 25022493045, 288466145),
    (0, 0, 850, 521, 198107287570, 172320834280, 29820356804, 464748293),
    (1, 0, 795, 655, 205661614553, 166921406336, 26935107456, 319566378),
    (1, 0, 820, 585, 273240962392, 207755581718, 28374896326, 451180657),
)


def images(omit, joint, p):
    laws = weights(omit, joint)
    assert sum(w for b, y, w in laws) == 1
    assert len(laws) == (39 if joint else 300 - omit)
    charges = [F(0), F(0)]
    g, _, e, _, full = norms(0)
    for b, y, w in laws:
        s = w * sum(
            a * m * (20 / w) ** j for j, (a, m) in enumerate(zip(p, y, strict=True))
        )
        assert w > 0 and s >= 0
        if b != 29:
            charges[0] += earlier * whole_density * max(w * p[0], s)
        else:
            d = 512 * CELLS[0]
            h = F(LIMIT, d)
            mean = s + h * e
            spectral = w * ev(p, 20 * g / (w * d)) + h * full
            assert 0 <= spectral <= 2**96 and mean >= 0
            charges[1] += earlier * (density * mean + spectral * F(1, 2**170))
    return charges


def price(omit, joint, alpha, ell, a, b, c, d):
    assert (alpha, ell) in PALETTE
    p = tuple(F(z, 10**15) for z in (a, b, c, 0, 0, 0, d))
    assert min(p) >= 0 and p[6] > 0
    center = F(645 if omit else 600, 1000)
    assert BASE + omit * omitted(3) <= center
    arg = F(alpha, 1000)
    assert all(
        interval(p, s * arg / 20, l + s * arg * center) >= 0 for s, l in hinges()
    )
    early, last = images(omit, joint, p)
    y = ceil(PPB * (early + last + F(1, 2**60)))
    tab = []
    for x in (1988606, 3899891):
        fee = 1 + ceil(F(ell * (x - 1), 1000))
        prob = ceil(PPB * (EXCEPTION + RETRY * (DELTA + F(y + fee, PPB))))
        tab.extend((fee, prob))
    print(omit, joint, alpha, ell, ceil(PPB * early), ceil(PPB * last), y, *tab)
    return tab


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert physical(29) == (0,) * 10
    assert all(1000 * TARIFF[i][4816] <= REF[i] for i in range(5))
    peers = [t for t in range(300) if (t - 150) % 64 == 0]
    assert peers == [22, 86, 150, 214, 278] and len(peers) == CELLS[3]
    assert all(physical(u // 10)[u % 10] == 3 for u in peers)
    assert BASE == F(19190611, 32000000)
    assert EXCEPTION == F(2307, PPB) and RETRY == F(200, 199) and DELTA == F(1, 65536)
    assert earlier == F(1000421, 10**6)
    print(
        "omission, joint blocks, image and response scales in thousandths, first 29 blocks, last block, Y, X and joint through 0 and 47 missing in ppb"
    )
    for r in PROFILES:
        _, s, _, t = price(*r)
        assert max(s, t) < 4000000


if __name__ == "__main__":
    main()
