"""How much b/2 lattice structure reaches each stage input of a real proof.

usage: python3 dumpcheck.py DUMP_DIR...   (directories written by BAD_DUMP, see run.sh)

For the logical digit table of each stage input S_h, with b its digit base, a cell is 128
consecutive digits. A lattice cell is a nonzero cell whose digits all lie in {0, -b/2}. If every
cell feeding a fold response were a lattice cell, the response would be a multiple of b/2 at
every coefficient (l5.md flag 1). The table prints, per stage, the zero cells, the lattice cells,
and the share of digits in {0, -b/2} among nonzero cells against 2/b for uniform digits.
"""
import os
import sys

STAGES = {3908608: ("S2", 16), 755712: ("S3", 16), 252416: ("S4", 32),
          114688: ("S5", 64), 81152: ("ST", 64)}


def main():
    print("run\tstage\tbase\tcells\tzero_cells\tlattice_cells\tdigit_share_in_lattice\tuniform_share")
    for d in sys.argv[1:]:
        for n, (stage, b) in sorted(STAGES.items(), key=lambda x: -x[0]):
            path = os.path.join(d, f"l{n}.i8")
            if not os.path.exists(path):
                continue
            raw = open(path, "rb").read()
            half = -(b // 2)
            cells = zero = lattice = 0
            hits = total = 0
            for start in range(0, len(raw), 128):
                cell = [x - 256 if x > 127 else x for x in raw[start:start + 128]]
                cells += 1
                if not any(cell):
                    zero += 1
                    continue
                h = sum(1 for x in cell if x == 0 or x == half)
                hits += h
                total += len(cell)
                lattice += h == len(cell)
            share = hits / total if total else float("nan")
            print(f"{os.path.basename(os.path.dirname(os.path.abspath(d)))}\t{stage}\t{b}\t{cells}\t{zero}\t{lattice}\t{share:.4f}\t{2 / b:.4f}")


if __name__ == "__main__":
    main()
