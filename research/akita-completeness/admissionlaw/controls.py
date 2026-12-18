"""Threshold checks and synthetic tensors. No reachability premise for the controls."""
from prices import LIMIT, ROOT, S, high_region, price
from math import isqrt
from subprocess import check_output
import json
import sys

sys.path.insert(0, str(ROOT/'single'))
from fixtures import dense, gram


def raised(aligned, count):
    assert 0 <= count <= 512
    rows = dense(aligned)
    for j in range(0, 2*count, 2):
        assert all(x % 9 == 0 for x in rows[j])
        rows[j] = [10 * (x//9) for x in rows[j]]
    return rows


def check(stats):
    energy, diag, cross = stats['energy'], stats['diagonal_off'], 2*stats['one_cross']
    result = price(energy, diag, cross)
    gap = 31*energy-S
    region = (0 < gap and energy <= 26_000_000 and 4*diag <= cross and
              (1000*gap)**2 <= 15**2*cross)
    if region:
        assert result['exhaustion_upper_ppb'] <= high_region()['exhaustion_upper_ppb']
    return dict(**result, diag=diag, cross=cross, sqrt_cross_floor=isqrt(cross), region=region)


def cases(validator):
    controls = {}
    for count in [0, 28, 150]:
        for aligned in [False, True]:
            name = ('aligned' if aligned else 'spread') + str(count)
            rows = raised(aligned, count)
            stats = gram(rows)
            data = ' '.join(str(x) for row in rows for x in row)
            values = check_output([validator], input=data, text=True)
            assert list(map(int, values.split())) == [
                stats['energy'], stats['diagonal_off'], 2*stats['one_cross']]
            assert stats['energy'] == 24_919_398 + 4256*count
            controls[name] = check(stats)
    for name, x in json.loads((ROOT/'single/fixtures.json').read_text()).items():
        if name.startswith('synthetic_'):
            assert check(x) == controls[name[10:]+'0']
        else:
            controls[name] = check(x)
    assert price(LIMIT)['exhaustion_upper_ppb'] < 646_000
    assert price(LIMIT+1)['exhaustion_upper_ppb'] == 10**9
    assert price(0, 0, 0)['method'] == 'mean'
    assert price(LIMIT, 0, 0)['method'] == 'constant'
    assert price(LIMIT+1, 0, 0)['exhaustion_upper_ppb'] == 10**9
    assert price(LIMIT+1, 10**16, 0)['exhaustion_upper_ppb'] == 10**9
    assert controls['spread28']['region'] and controls['aligned150']['region']
    assert controls['spread150']['exhaustion_upper_ppb'] == 10**9
    assert controls['main_without_suffix']['exhaustion_upper_ppb'] == 10**9
    return controls


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError('assertions required')
    print(json.dumps(cases(sys.argv[1]), indent=2))
