"""Evaluate the test even if each of the optional slots is chosen adversarially."""
from csv import DictReader
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import ceil
from pathlib import Path
from columns import PLANS, ROOT, SCALE, ceiling_at, residual


def worst_column(j, costs, r):
    required = {12,13,16,17,18,19,20,21,22}
    optional = {0,1,2,3,4,5,10,11,23,24,25,26,27,28}
    fixed = 0
    slots = []
    energy = 0
    for i in range(j, 6144, 512):
        b = (i-3312)//80
        if b in required:
            fixed += 1
        elif b in optional:
            slots.append(costs[i])
        else:
            energy += costs[i]
    assert fixed+len(slots) <= 5
    return max(residual(r, fixed+sum(take), energy+sum(x for x,y in zip(slots, take) if not y))
               for take in product([0,1],repeat=len(slots)))


def test(name, digest):
    data = Path(name+".bin").read_bytes()
    assert sha256(data).hexdigest()==digest
    tape = memoryview(data).cast("b")
    assert len(tape)==6144*128 and max(map(abs,tape))<=16
    costs = [sum(x*x for x in tape[i:i+128]) for i in range(0,len(tape),128)]
    images = [int(x) for x in Path(name+".energies").read_text().splitlines()]
    assert len(images)==12 and 0 <= min(images) <= max(images) <= 2759680
    fail = F(sum(ceiling_at(sum(costs[j::512])) for j in range(512)), SCALE)
    ratios = []
    for r, _, _ in PLANS:
        fee = sum(worst_column(j,costs,r) for j in range(512))
        ratios.append(ceil(F(fee*10000,2064*ceiling_at(r))))
    assert max(ratios) < 10000 and fail < F(22,100)
    assert images[9] <= 1029572
    print(name, sum(costs), images[9], sum(images), ceil(fail*10000), *ratios)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    with (ROOT/"shifts/hashes.tsv").open() as f:
        pins = {r['case']:r['witness'] for r in DictReader(f, delimiter='\t')}
    print("profile E3 T9 T_all fail_bp exterior_ratio_bp", *[r for r,_,_ in PLANS])
    for profile in ("constant","alternating","field"):
        test(profile, pins[profile])
