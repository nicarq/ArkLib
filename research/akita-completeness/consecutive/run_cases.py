from pathlib import Path
from hashlib import sha256
import json,subprocess,sys
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base.parent/'moving'))
from root import emit,instance,placement
from run import coords,stream,zero,tensor,tables,old,tail_table,analyze

def write_input(bucket,key):
    instance(key)
    emit([(128*bucket+29+i%6,k,s) for i,(_,k,s) in enumerate(placement(key))])
    if bucket==0 and key==0:
        assert Path("root").read_bytes()==(base.parent/'moving/controls/blocked.root').read_bytes()
def digest(f):return sha256(Path(f).read_bytes()).hexdigest()
def run(out,bucket,key,cmd):
    write_input(bucket,key)
    rec=dict(bucket=bucket,first=128*bucket+29)
    for name in ('root','points','masks','fixture'):rec[name]=digest(name)
    _,_,p,eta,rho=coords(stream(key))
    factor=tensor(p[2:],eta,rho)
    rec['tensor']=factor
    assert factor!=zero
    with (out/f'case{bucket}.log').open('wb') as log:
        status=subprocess.run(cmd,stdout=log,stderr=subprocess.STDOUT)
    rec['code']=status.returncode
    if status.returncode in (0,1):
        rec['certificate']=digest('certificate')
        rec['score']=digest('score.json')
        try:tables(old.read(Path('.'),'fixed'))
        except AssertionError:rec['tables']=False
        else:rec['tables']=True
        try:rec.update(analyze(json.loads(Path('score.json').read_text()),tail_table(Path('tails'))))
        except (AssertionError,KeyError) as e:rec['energy_error']=type(e).__name__
    print(json.dumps(rec),flush=True)
if __name__=='__main__':
    out=Path(sys.argv[1])
    out.mkdir(exist_ok=True)
    for i in range(8):run(out,i,0,['./rank']+sys.argv[2:])
