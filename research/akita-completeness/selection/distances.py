"""All weight-one through weight-four binary tests on a fixed admissible support tuple."""
import json
import math
import os
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def support(rank):
    assert 0 <= rank < 2**98 < math.comb(128,31)
    out = []
    for w in range(31,0,-1):
        a = max(i for i in range(128) if math.comb(i,w) <= rank)
        rank -= math.comb(a,w)
        out.append(a)
    assert rank == 0
    return sorted(out)


def census(exe,supports):
    for s in supports:
        assert len(s)==len(set(s))==31
        assert sum(math.comb(v,k+1) for k,v in enumerate(s)) < 2**98
    text = ' '.join(str(i) for v in supports for i in v)
    out = subprocess.run([exe], input=text, text=True, check=True, capture_output=True).stdout
    hist = []
    for k,line in enumerate(out.splitlines()):
        it = iter(map(int,line.split()))
        h = dict(zip(it,it,strict=True))
        assert sum(h.values()) == math.comb(128,k+1)
        hist.append(h)
    assert len(hist) == 4
    return dict(supports=supports, minimum=[min(h) for h in hist], hist=hist)


def examples():
    with TemporaryDirectory(dir=HERE) as temp:
        exe = Path(temp)/'distance'
        subprocess.run(['rustc','--edition=2021','-C','opt-level=3','-C','overflow-checks=yes',
                        HERE/'distance.rs','-o',exe],check=True,env=dict(os.environ,TMPDIR=temp))
        def sample(i):
            return support(int.from_bytes(sha256(f'fold-support-{i}'.encode()).digest(),'big')%2**98)
        return {key:census(exe,v) for key,v in [
            ('four', [sample(i) for i in range(4)]),
            ('paired', [sample(0),sample(1)]*2),
            ('same', [sample(0)]*4),
            ('initial', [support(0)]*4)
        ]}


if __name__ == '__main__':
    assert __debug__
    print(json.dumps(examples(),indent=2))
