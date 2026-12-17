from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys
from tape import tape
from masks import challenges
from hashlib import sha256

root=Path(__file__).resolve().parent
if __name__=='__main__':
    assert sys.argv[1]=='replay'
    engine=Path(sys.argv[2]).resolve()
    file=root/'independent.bin'
    seeds=file.read_bytes()
    assert len(seeds)==256
    with TemporaryDirectory(dir=root) as temp:
        work=Path(temp)
        for i in range(8):
            k=int.from_bytes(seeds[i*32:(i+1)*32],'big')
            t=tape(k)
            c=challenges(k)
            (work/'setup').write_bytes(t)
            (work/'masks').write_bytes(c)
            result=subprocess.run([engine,'setup','2'],cwd=work,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            status='PASS' if result.returncode==0 else 'FAIL'
            out=(f'{i} {status} '+sha256(t).hexdigest()+' '+sha256(c).hexdigest()+'\n').encode()+result.stdout
            log=root/f'probe{i}.log'
            assert log.read_bytes()==out
            print(i,status,flush=True)
