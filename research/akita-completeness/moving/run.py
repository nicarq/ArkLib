from pathlib import Path
import json,sys,subprocess
from hashlib import sha256
from root import instance,placement,stream
from field import coords,tensor,zero
from verify import tables,old
from bounds_energy import analyze,tail_table
here=Path(__file__).resolve().parent
def samples():
    b=(here/'independent.bin').read_bytes()
    assert len(b)==256
    seeds=[int.from_bytes(b[i:i+32],'big') for i in range(0,256,32)]
    assert len(set(seeds))==8 and min(seeds)>3
    return seeds
def trial(location,tag,key,tails):
    instance(key)
    root=placement(key)
    rec=dict(tag=tag,blocks=[r[0] for r in root[:6]],positions=len({k for b,k,s in root}),
        coefficients=len({(b,k//5) for b,k,s in root}),positive=sum(s>0 for b,k,s in root))
    for name in ('root','points','masks','fixture'):
        rec[name]=sha256(Path(name).read_bytes()).hexdigest()
    (location/(tag+'.root')).write_bytes(Path('root').read_bytes())
    _,_,tail,eta,rho=coords(stream(key))
    rec['factor']=tensor(tail[2:],eta,rho)
    proc=subprocess.run(['./check'],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (location/(tag+'.log')).write_bytes(proc.stdout)
    rec['code']=proc.returncode
    rec['rank']=proc.returncode==0 and rec['factor']!=zero
    if rec['rank']:
        p=subprocess.run(['./moments','fixture','fixed'],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        if p.returncode:
            rec.update(moment_error=p.returncode,rank=False)
        else:
            rec['moments']=sha256(p.stdout).hexdigest()
            try:tables(old.read(Path('.'),'fixed'))
            except AssertionError:rec.update(table_error=True,rank=False)
            if rec['rank']:
                try:rec.update(analyze(json.loads(p.stdout),tails))
                except (AssertionError,KeyError) as err:rec.update(energy_error=type(err).__name__)
    print(json.dumps(rec),flush=True)
if __name__=='__main__':
    out=Path(sys.argv[1])
    tails=tail_table(Path('tails'))
    keys=samples() if sys.argv[2]=='fresh' else list(range(4))
    for i,k in enumerate(keys):
        trial(out,sys.argv[2]+str(i),k,tails)
