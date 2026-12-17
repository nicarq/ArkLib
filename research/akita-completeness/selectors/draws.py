from pathlib import Path
from hashlib import sha256
import subprocess,sys,json
from point import stream
from field import coords,tensor,zero
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'denseb'))
from tape import tape
from masks import challenges
from verify import tables,old
def seeds():
    b=(here/'draws.bin').read_bytes()
    z=[int.from_bytes(b[i:i+32],'big') for i in range(0,len(b),32)]
    assert len(b)==256 and len(set(z))==8 and min(z)>0
    return z
def test(i,k,location):
    records={}
    for name,fun in [('fixture',tape),('masks',challenges),('points',stream)]:
        raw=fun(k)
        Path(name).write_bytes(raw)
        records[name]=sha256(raw).hexdigest()
    a,b,r,eta,rho=coords(raw)
    theta=tensor(r[2:],eta,rho)
    assert all(v!=zero for v in a+b+r+eta+rho)
    records['theta']=theta
    proc=subprocess.run(['./check','fixture'],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (location/f'draw{i}.log').write_bytes(proc.stdout)
    rows=proc.stdout.decode().splitlines()
    expected=[i for i in range(30) if i!=24]
    success=(proc.returncode==0 and theta!=zero and list(map(int,rows[0].split()[1:]))==expected
        and min(map(int,rows[1].split()))>0 and all(s.endswith('rank=29/29') for s in rows[2:4]))
    records['rankPass']=success
    if success:
        x=subprocess.check_output(['./moments','fixture','fixed'])
        tables(old.read(Path('.'),'fixed'))
        records['moments']=sha256(x).hexdigest()
        (location/f'draw{i}.json').write_bytes(x)
    print(json.dumps(dict(index=i,**records)),flush=True)
if __name__=='__main__':
    location=Path(sys.argv[1])
    for i,k in enumerate(seeds()):test(i,k,location)
