from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"score"))
from cubic import fourth_joint, rawRoot, ceildiv, read

N = 512


def moments(name):
    low,traces,harm,parity,triples = [read(name+s) for s in
        (".bounds",".trace",".harm",".par",".trip")]
    for data in (low,traces,harm,parity,triples):
        assert [row[0] for row in data]==list(range(N))
    upper = []
    for i,row in enumerate(low):
        assert row[4]<=1 and harm[i][8]>=784000000
        assert 683*harm[i][1]<=100*10**9
        v,q = fourth_joint(row,parity[i],harm[(i-171)%N],triples[i][1])
        assert v<=635000 and q<=121*10**10
        high = rawRoot(traces[i],ceildiv(9*row[2],126976**2))
        assert high<=48
        upper.append((v,q,high))
    print(name,*map(max,zip(*upper)))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    print("prefix, low plus fundamental second and fourth, raw high fourth root")
    for name in json.loads(Path("inputs.json").read_text()):
        moments(name)
