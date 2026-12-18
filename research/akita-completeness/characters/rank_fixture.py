import sys
from late_rank import ROOT, digits_at, root, test

sys.path.insert(0,str(ROOT))
from coupled import fixture


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    selected=root()
    fixture.verify=lambda _: test(selected)
    fixture.rows=lambda _: (digits_at(i,selected) for i in range(1024))
    fixture.stage("rank56")
