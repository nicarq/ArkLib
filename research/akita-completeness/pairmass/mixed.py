from fractions import Fraction as F
from math import ceil
from pathlib import Path
import json
from quadratic import bound, arithmetic, BUDGET, N, verify
from projected import LIMIT

SHARED = F(4,10**6)
LEFT = F(206,10**6)


def loss(mass,gap):
    n = gap**2//4096000
    return mass*F(100,271)**n


def clear():
    assert 1+1+F(1,2)+F(1,6)+F(1,24)+F(1,120)>F(271,100)
    low,leading = 42*448,27*448
    assert loss(low**2,28000)<1
    assert loss(low*leading,30000-6000)<1
    assert loss(low**2*leading**2,28000-12000)<1
    assert loss(low*leading**3,30000-18000)<100
    assert 420*832<=350000 and 683*416+100<=285000
    first = 350000*100+1+285000
    second = 100+285000
    total = F(2*(first+2*second),10**12)
    assert total<F(72,10**6)
    assert LEFT+SHARED+LIMIT==BUDGET
    return total


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    verify()
    arithmetic()
    total = clear()
    print("prefix, mixed ppb, remaining covariance ppm floor using uniform opening budget")
    for name,(cells,rows) in json.loads(Path("inputs.json").read_text()).items():
        _,room,weights = bound(name,cells,rows)
        delta = total*(sum(weights)/N)**2
        assert delta<=SHARED
        print(name,ceil(delta*10**9),int(10**6*(room-LIMIT-delta)))
