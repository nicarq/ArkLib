"""Look for the dangerous S2 cell pattern of columnlaw/filler.py at built prefixes.

Run in the WORK directory of run.sh with numpy: python structure.py NAME...
A cell is the 128 entries of one S2 small entry; a pair is cells r and r+512
in all 30 blocks. filler.py shows that dense cells whose entries are all even,
or all multiples of 4 or 8, raise the low response energy unless about four
generic dense cells share the pair. For each prefix this prints, per pair,
the number of nonzero cells, of nonzero cells with only even entries, and of
dense generic cells (at least 64 nonzero entries, some odd), as the minimum,
mean and maximum over the 512 pairs.
"""
import sys
import numpy as np


def report(name):
    src = np.fromfile(name+".source", dtype=np.int8).reshape(30, 1024, 128).astype(np.int64)
    nonzero = (src != 0).any(axis=2)
    even = nonzero & (src % 2 == 0).all(axis=2)
    four = nonzero & (src % 4 == 0).all(axis=2)
    dense = ((src != 0).sum(axis=2) >= 64) & ~(src % 2 == 0).all(axis=2)

    def pairs(mask):
        per = mask[:, :512].sum(axis=0)+mask[:, 512:].sum(axis=0)
        return f"{per.min():2d}/{per.mean():5.1f}/{per.max():2d}"

    per_dense = dense[:, :512].sum(axis=0)+dense[:, 512:].sum(axis=0)
    per_even = even[:, :512].sum(axis=0)+even[:, 512:].sum(axis=0)
    risky = int(((per_even > 0) & (per_dense < 4)).sum())
    print(f"{name:20s} per pair min/mean/max: nonzero {pairs(nonzero)} | all-even nonzero "
          f"{pairs(even)} | multiple-of-4 nonzero {pairs(four)} | dense generic {pairs(dense)} | "
          f"pairs with an even cell and under 4 dense generic cells {risky}")


if __name__ == "__main__":
    for name in sys.argv[1:]:
        report(name)
