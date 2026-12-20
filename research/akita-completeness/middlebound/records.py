"""Read the first-harmonic input pairs and the matched low-pair distances."""
import lzma
import struct
import sys
from hashlib import sha256
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT/"collective"))
import support
sys.path.insert(0, str(ROOT/"score"))
from cubic import fourth_joint, triple_cost
from colex import FAMILIES

NAMES = tuple(f"classzero0_s{i}" for i in range(5))+("classzero3_s0",)
HEADER = struct.Struct("<HHH")
SIZE = 30*2*128


def indices(name):
    return [i for i, g in enumerate(support.source.GAMMA[name]) if g > 200]


def rebuild(staged, destination):
    with lzma.open(destination, "xb", preset=5) as out:
        for number, name in enumerate(NAMES):
            base = staged/"roots3"/name
            raw = base.with_suffix(".source").read_bytes()
            tape = np.frombuffer(raw, dtype=np.int8).reshape(30, 1024, 128)
            triples = base.with_suffix(".trip").read_bytes()
            table = [tuple(map(int, row.split())) for row in triples.splitlines()]
            assert [i for i, _ in table] == list(range(512))
            print(name, sha256(raw).hexdigest(), sha256(triples).hexdigest())
            for r in indices(name):
                out.write(HEADER.pack(number, r, table[(r+171) % 512][1]))
                out.write(tape[:, [r, r+512], :].tobytes())


def read():
    with lzma.open(HERE/"selected.bin.xz", "rb") as inp:
        for number, name in enumerate(NAMES):
            columns = support.source.inputs(None, name)[0]
            for r in indices(name):
                h, address, distance = HEADER.unpack(inp.read(HEADER.size))
                assert (h, address) == (number, r)
                j = (3*r+1) % 512
                c = columns[j]
                i = (171*j) % 512
                assert i == (r+171) % 512 and c["j"] == j
                harm = [r]+c["harm"]
                assert fourth_joint([i]+c["low"], [i]+c["par"], harm, distance) == (
                    c["lm_var"], c["lm_fourth"])
                pair = np.frombuffer(inp.read(SIZE), dtype=np.int8).reshape(30, 2, 128)
                assert pair.min() >= -16 and pair.max() <= 16
                yield name, r, pair, triple_cost(distance, harm)
        assert not inp.read(1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    rebuild(*map(Path, sys.argv[1:]))
