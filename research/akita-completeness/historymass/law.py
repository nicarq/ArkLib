"""Model the full production row and count the adaptive choices of its high image law."""
from fractions import Fraction as F
from functools import cache
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'extension'))
from bounds import Q, geometry, unit_certificate

LOW = 256
FIRST = 16
LAST = 22
BLOCKS = range(FIRST, LAST+1)
WIDTH = 1024
N = 128


def physical_row():
    geometry()
    assert unit_certificate()['order_mod_256'] == 64
    assert 2*32**2 < Q
    data = json.loads((ROOT/'witness/input/fp32_dense.aks').read_text())
    sched, = [v['schedule'] for v in data['rows'] if v['schedule']['root']['input_witness_len'] == 2**30]
    profile = []
    for level in [sched['root']] + sched['recursive_folds'][:5]:
        group, = level['params']['groups']['entries']
        matrix = group['profile']['inner']['matrix']
        op = group['opening']
        profile.append((matrix['input_width'], matrix['output_rank'],
                        group['profile']['blocks']['live_blocks'], op['log_basis_open'],
                        op['num_digits_open'], op['num_digits_fold']))
    assert profile[:4] == [(2560, 1, 1024, 3, 11, 6), (256, 1, 110, 4, 8, 3),
                           (1024, 10, 30, 4, 8, 3), (512, 8, 12, 5, 7, 2)]
    assert (ROOT/'refs/schedule-catalog.tsv').read_text().splitlines()[93].split('\t')[5] == '73231'
    fixed = 2560*6 + 1024*11*256//2048
    t1 = 256*3*16 + 110*8*512//128
    t2 = 1024*3 + 30*8
    assert (fixed, t1, t2) == (16768, 15808, 3312)
    origins = [(i-t1)//128 for i in range(16*1024, 23*1024)]
    assert set(origins) == set(range(4, 61)) and (max(origins)+1)*256 <= fixed
    slots = [(i-t2)//8 for i in range(9*512, 10*512)]
    assert slots == [x for x in range(162, 226) for _ in range(8)]
    live = {a: sorted({index//10 for index in slots if index % 10 == a}) for a in range(10)}
    assert all(live[a] == list(BLOCKS) for a in (4, 5))
    assert all(live[a] == list(BLOCKS)[:-1] for a in range(6, 10))
    assert 8*512 == 4*1024 == LOW*16
    assert {b for indices in live.values() for b in indices} == set(BLOCKS)
    return live


@cache
def inverse_mass():
    bits = 7 * 128 * 4 + 10
    assert 16**(7*128)*WIDTH == 2**bits
    regular = F(0)
    for r, s in product(range(1, 8), repeat=2):
        k = r+s
        projected = max(r-1, 1)+max(s-1, 1)
        d = 64*(2*k+4*projected)
        cost = F(2**(bits*k), Q**d)
        assert cost < F(1, 2**17387)
        regular += cost
    assert regular < F(1, 2**17381)
    last = F(1, Q**256)
    assert last+regular < F(1, 2**8191)
    assert F(Q**512)*regular < F(1, 2**996)
    assert F(Q**128)*last < F(1, 2**4095)
    return regular+last


def variation(order):
    assert 0 <= order <= 255
    bound = F(1, 2**(4095-16*order))
    assert bound**2 >= Q**order * inverse_mass()
    return bound


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    groups = physical_row()
    print("fixed earlier rows 4 through 60, 64 T2 images, 512 packed positions")
    print("image counts by A2 output", *(len(groups[a]) for a in range(10)))
    print("sum of inverse sizes below 2^-8191 across the two cases and 49 rank pairs")
    print("order 192 mean L1 discrepancy at most 2^-" + str(variation(192).denominator.bit_length()-1))
