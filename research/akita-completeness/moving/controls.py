from run import Path,instance,placement,tail_table,analyze,subprocess,tables,old,sys,json
from root import emit
from hashlib import sha256

def aligned():
    return [(800+i%6,i//6,1) for i in range(56)]
def blocked():
    return [(29+i%6,k,s) for i,(_,k,s) in enumerate(placement(0))]
def controls(out):
    tails=tail_table(Path('tails'))
    for name,entries in [('aligned',aligned()),('blocked',blocked())]:
        instance(0)
        emit(entries)
        (out/(name+'.root')).write_bytes(Path('root').read_bytes())
        m=subprocess.run(['./moments','fixture','fixed'],capture_output=True)
        result={'tag':name,'moments_code':m.returncode}
        if m.returncode:
            result['error']=m.stderr.decode()
            print(json.dumps(result),flush=True)
            continue
        result['moments']=sha256(m.stdout).hexdigest()
        try:
            tables(old.read(Path('.'),'fixed'))
            result['tables']=True
        except AssertionError:result['tables']=False
        try:result.update(analyze(json.loads(m.stdout),tails))
        except (KeyError,AssertionError) as err:result['energy_error']=type(err).__name__
        p=subprocess.run(['./check'],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (out/(name+'.log')).write_bytes(p.stdout)
        result['structural_code']=p.returncode
        print(json.dumps(result),flush=True)
if __name__=='__main__':controls(Path(sys.argv[1]))
