import re
import sys
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

_HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parent))
from joint_gate import _layout
from residual_tape import _trace

assert __debug__


def _replay(work):
    for n,build in enumerate((_trace,_layout)):
        path = work / str(n)
        path.mkdir()
        build(path)
    for n in range(1,11):
        doc = (_HERE / f"{n:02d}.md").read_text()
        block, = re.findall(r"^```python\n(.*?)^```$",doc,re.S | re.M)
        print(f"Method {n:02d}",flush=True)
        run([sys.executable,"-I","-B","-c",
             "import sys\nsys.path.insert(0,sys.argv[2])\n"+block,work,_HERE.parent],
            cwd=_HERE.parent,check=True)
    for name in ("fixed","dense_supports","donors","prices","floor","order"):
        run([sys.executable,"-I","-B",_HERE / f"{name}.py",work],cwd=_HERE.parent,check=True)


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        _replay(Path(folder))
