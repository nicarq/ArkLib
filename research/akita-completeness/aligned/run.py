from pathlib import Path
from hashlib import sha256
import sys, json, subprocess, gzip
from energy import analyze, tail_table
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base.parent/'moving'))
from root import instance, stream
from field import coords, tensor, zero
from verify import old,tables

def keys():
    blob=(base/'seeds.bin').read_bytes()
    seeds=[int.from_bytes(blob[i:i+32],'big') for i in range(0,128,32)]
    assert len(blob)==128 and min(seeds)>0 and len(set(seeds))==4
    return [0]+seeds
def digest(f):
    return sha256(Path(f).read_bytes()).hexdigest()
def sample(i,output,exe,grid):
    key=keys()[i]
    instance(key)
    Path('root').write_bytes((base.parent/'moving/controls/aligned.root').read_bytes())
    rec=dict(index=i)
    for name in ('root','fixture','points','masks'):rec[name]=digest(name)
    _,_,x,eta,rho=coords(stream(key))
    rec['tensor']=tensor(x[2:],eta,rho)
    assert rec['tensor']!=zero
    with (output/f'case{i}.log').open('wb') as log:
        status=subprocess.run([exe],stdout=log,stderr=subprocess.STDOUT)
    rec['code']=status.returncode
    if rec['code']==0:
        for k in ('witness5','witness6','score.json'):
            rec[k]=digest(k)
            if not i:
                (output/(k+'.gz')).write_bytes(gzip.compress(Path(k).read_bytes(),mtime=0))
        tables(old.read(Path('.'),'fixed'))
        rec['tables']=True
        rec.update(analyze(json.loads(Path('score.json').read_text()),grid))
    print(json.dumps(rec),flush=True)
if __name__=='__main__':
    out=Path(sys.argv[1])
    out.mkdir(exist_ok=True)
    grid=tail_table(Path(sys.argv[3]))
    for i in map(int,sys.argv[4:]):
        sample(i,out,sys.argv[2],grid)
