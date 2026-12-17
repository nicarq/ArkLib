from pathlib import Path
import json
from tempfile import TemporaryDirectory
import subprocess
import sys
from hashlib import sha256
from tape import tape
from masks import challenges
from bounds import score
from next import calculation
from verify import tables,old
root=Path(__file__).resolve().parent

def additional(engine,folder):
    seeds=(root/'independent.bin').read_bytes()
    assert len(seeds)==256
    for i in range(8):
        k=int.from_bytes(seeds[i*32:(i+1)*32],'big')
        t=tape(k)
        c=challenges(k)
        (folder/'setup').write_bytes(t)
        (folder/'masks').write_bytes(c)
        a=subprocess.check_output([engine,'setup','2','fixed'],cwd=folder)
        tables(old.read(folder,'fixed'))
        j=json.loads(a)
        d=dict(index=i,tape=sha256(t).hexdigest(),coins=sha256(c).hexdigest(),moments=sha256(a).hexdigest())
        try:
            s=score(j,False)
            d.update(trace=s['hi'],stdev=s['stdev_ceiling'],raw=s['estimates'][-2]['joint_success_lower_ppm'],
                     joint=calculation(2,j)['between_l3_l4_lower_ppm'])
        except AssertionError:
            d.update(failed=True)
        print(json.dumps(d),flush=True)

if __name__=='__main__':
    with TemporaryDirectory(dir=root) as w:
        additional(Path(sys.argv[1]).resolve(),Path(w))
