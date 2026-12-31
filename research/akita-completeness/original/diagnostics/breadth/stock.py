import hashlib
import sys
from fractions import Fraction
from math import comb
from subprocess import run
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

import numpy as np

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from joint_gate import _layout
from physical import later
from residual_tape import _trace

_HASHES = (
    "9ff51d9754897b9461f6b10d82bc544329dab4ca31d5b865f0ac69ef92eee323",
    "21d48898cf34029a0847c14bd13d54dcba0d71fa04d18e3a116c22a913ca13ed",
)
_DUAL = (
    ({23:33619,25:94682,47:390382,51:289508,67:607511,153:440146,179:247978},
     {9:175681,47:1008,51:495290,67:503499,70:322018,179:113154}),
    ({42:442583,200:657851,418:298392,507:201174},
     {42:142125,43:277847,200:657851,240:294384,418:20545,468:196137,507:11110}),
)


def _witness(root,h):
    blob = (root/"third.i8").read_bytes()
    assert hashlib.sha256(blob).hexdigest() == _HASHES[h]
    x = np.zeros((12,512,128),dtype=np.int16)
    x.ravel()[:5904*128] = np.frombuffer(blob,np.int8)
    assert np.abs(x).max() <= 16
    return x


def _faces(x,h):
    t = np.abs(x).sum(axis=-1)
    out = []
    for k,w in enumerate(_DUAL[h]):
        values = sorted(int(z) for z in sum(v*t[:,j] for j,v in w.items()) for _ in range(31))
        cap = (495 if k else 511)*128*sum(w.values()) + k*sum(values)
        used = sum((1+k)*sum(values[:d]) <= cap for d in range(1,373))
        assert (1+k)*sum(values[:used]) <= cap < (1+k)*sum(values[:used+1])
        out.append(372-used)
    assert out == ([235,113],[245,124])[h]
    print('fixed positions, dependent positions', *out)


def _anchors(x,h):
    counts = (x!=0).sum(axis=2)
    w = ({34:1232,44:1255,51:3022,73:656,94:1140,110:2007,182:49},
         {0:7850,33:685,42:39,57:46,492:8079})[h]
    mass = sorted(int(z) for z in sum(v*counts[:,j] for j,v in w.items()) for _ in range(31))
    cap = 256*sum(w.values())
    k = (2,4)[h]
    assert sum(mass[:k]) <= cap < sum(mass[:k+1])
    size = sum(comb(372,r) for r in range(k+1))
    assert size*2**(355,342)[h] < 2**372
    t = np.abs(x).sum(axis=2)
    w = _DUAL[h][0]
    c = 32*sum(v*t[:,j] for j,v in w.items())//(128*sum(w.values()))
    r = Fraction((995,994)[h],1000)
    bound = r**(-511*32)
    for a in c:
        bound *= ((1+r**int(a))/2)**31
    assert bound*2**(32,48)[h] < 1
    print('conflict flips, count per anchor, down-set bits',k,size,(32,48)[h])


def _rotate(row,k):
    y = np.roll(row,k,axis=1)
    y[:,:k] *= -1
    return y


def _inference(x):
    rng = Random(15491)
    a = np.stack([_rotate(row,k).ravel() for row in x
                  for k,v in enumerate(later(rng.getrandbits(129))) if v])
    assert a.shape == (372,65536)
    counts = np.count_nonzero(a,axis=0)
    pivot = np.arange(0,65536,128)
    z = a[:,pivot].astype(np.int64)
    assert all(65521%i for i in range(2,257))
    rank = 0
    for j in range(z.shape[1]):
        candidates = np.flatnonzero(z[rank:,j])
        if not len(candidates):
            continue
        i = rank+candidates[0]
        z[[rank,i]] = z[[i,rank]]
        z[rank] = (z[rank]*pow(int(z[rank,j]),-1,65521))%65521
        block = z[rank+1:,j:]
        block[:] = (block-block[:,:1]*z[rank,j:])%65521
        rank += 1
    assert not z[rank:].any()
    print('independent columns, largest incident sign set',rank,int(counts.max()))


def _draws(x):
    rng = Random(15491)
    hits = []
    for _ in range(256):
        z = np.zeros((512,128),dtype=np.int16)
        for row in x:
            for k,v in enumerate(later(rng.getrandbits(129))):
                if v:
                    z[:,k:] += v*row[:,:128-k]
                    z[:,:k] -= v*row[:,128-k:]
        hits.append(((z < -528) | (z > 495)).ravel())
    violations = np.stack(hits)
    count = violations.sum(axis=1)
    print('pass, violations, unordered pairs, largest count',int((count==0).sum()),
          int(count.sum()),int((count*(count-1)//2).sum()),int(count.max()))


def _bounds(x,h):
    rng = Random(15491)
    taps = np.array([np.flatnonzero(later(rng.getrandbits(129))) for _ in x],np.int8)
    assert taps.shape == (12,31)
    with TemporaryDirectory() as folder:
        binary = Path(folder)/"overlap"
        run(["clang++","-std=c++20","-O3","-Wall","-Wextra","-Werror",
             Path(__file__).with_name("overlap.cpp"),"-o",binary],check=True)

        def measure(grid):
            payload = grid.astype(np.int8).tobytes()+taps.tobytes()
            result = run([binary],input=payload,capture_output=True,check=True)
            return tuple(map(int,result.stdout.split()))

        assert measure(x*0)==(1,12,0,0,0,0,0)
        uniform = measure(x*0+4)
        tail = sum(comb(372,i) for i in range(373) if not -528 <= 4*(2*i-372) <= 495)
        assert uniform[:2] == (1,12)
        assert uniform[2]*2**372 <= 65536*tail*10**9 <= uniform[3]*2**372
        for bound in uniform[4:]:
            assert (bound-1)*2**372 <= 128*tail*10**9 <= bound*2**372
        counts = measure(x)
        assert counts == ((512,0,73615288,73615364,73615364,73615364,73615296),
                          (400,4,7247037125,7247037171,4976486049,4517277160,2401237009))[h]
        print("distinct columns, common rows, prices in billionths",*counts)


def _check(root,h):
    x = _witness(root,h)
    _faces(x,h)
    _anchors(x,h)
    _inference(x)
    _draws(x)
    _bounds(x,h)


if __name__ == '__main__':
    for h,build in enumerate((_trace,_layout)):
        if len(sys.argv) == 2:
            _check(Path(sys.argv[1])/str(h),h)
        else:
            with TemporaryDirectory() as work:
                build(Path(work))
                _check(Path(work),h)
