"""Deterministic no-rejection certificate for the two saved ideal histories."""
from pathlib import Path
import hashlib
import json
import sys
from fractions import Fraction as F

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT/'extension'), str(ROOT/'independent'), str(ROOT/'witness')]
import audit
import occupied
from prefix import pack
from law import scalar_law, split, fixed_source


def inspect(coins):
    _,known,raw,_ = audit.replay(coins)
    assert len(raw)==5904*128
    slots = [[b if b<128 else b-256 for b in raw[j:j+128]]
             for j in range(0,len(raw),128)] + [[0]*128]*240
    cap = [sum(sum(sorted(map(abs,slots[j+i*512]),reverse=True)[:31]) for i in range(12))
           for j in range(512)]
    assert max(cap)<=495
    assert fixed_source(slots[:5904])==(max(cap),0)
    index = cap.index(max(cap))
    probs = scalar_law([slots[index+i*512] for i in range(12)],0)
    assert max(map(abs,probs)) <= cap[index]
    low = [sum(n for z,n in probs.items() if split(z)[0]==x) for x in range(-16,16)]
    assert sum(low)==sum(probs.values())
    return dict(digest=hashlib.sha256(raw).hexdigest(), outgoing_known=hashlib.sha256(known).hexdigest(),
                max_envelope=max(cap), all_supports_pass=True,
                inspected_position=index, inspected_coefficient=0,
                selected_low_prob_ppb_floor=[n*10**9//sum(low) for n in low],
                selected_mean_low_sq=str(F(sum(x*x*n for x,n in zip(range(-16,16),low)),sum(low))))


def obstruction():
    v=(-8,)*128
    assert pack((-8,0,0,0)*16+(-8,)*64)==v
    a=scalar_law([v,v]+[(0,)*128]*10,0)
    assert max(a)==496 and min(a)==-496
    weights = 512*224
    mean = weights * F(sum(n*split(z)[0]**2 for z,n in a.items()),sum(a.values()))
    cap=weights*256
    assert mean==14680064 and cap==29360128
    t=10800000
    fail=128*F(a[496],sum(a.values()))
    assert fail==F(1,2**55)
    lower=(mean-t)/(cap-t)-fail
    assert lower>F(209,1000)
    return dict(scope='packed input relaxation only', mean_low_energy=int(mean), maximum=cap,
                one_draw_rejection_upper=str(fail), selected_tail_lower=str(lower),
                selected_tail_lower_ppm=int(lower*10**6))


if __name__=='__main__':
    assert __debug__
    print(json.dumps(dict(original=inspect(audit.read('reachability/coins.json')),
                          dependent=inspect(occupied.tape()[0]), synthetic=obstruction()),indent=2))
