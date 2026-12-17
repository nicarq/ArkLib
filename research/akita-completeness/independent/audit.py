"""Rust coefficient replay of prescribed coins and independent centered second moments."""
import json,hashlib,subprocess,tempfile,os
from fractions import Fraction as F
from pathlib import Path
from math import isqrt,ceil
P=Path(__file__).resolve().parent
root=P.parent
def read(path):
    return json.loads((root/path).read_text())
def stream(c):
    yield len(c['setup'])
    for j,v in c['setup'].items():
        yield int(j)
        yield v
    yield len(c['root'])
    for row in c['root']:
        yield from row
    row,=[x["schedule"] for x in read("witness/input/fp32_dense.aks")['rows']
          if x['schedule']['root']['input_witness_len']==1<<30]
    for h,l in enumerate([row['root']]+row["recursive_folds"][:4]):
        r=l['params']
        item,=r['groups']['entries']
        p,o=item['profile'],item['opening']
        b=p["blocks"]['live_blocks']
        a=p['inner']['matrix']; m=p['outer']['matrix']
        method=o['opening_method']
        if h==4:
            assert a['security_route']['L2']['response_l2_sq_cap']==776026197
            assert (a['input_width'],b,l['input_witness_len'])==(256,8,252416)
            return
        d=a['security_route']['Linf']['ring_dimension']
        dim=m['sis_table_key']['ring_dimension']
        assert o['num_digits_open']==p['outer']['digits']['num_digits']
        assert o['log_basis_open']==p['outer']['digits']['log_basis']
        car=d if method=='EvaluationTrace' else method['SubringCoefficientPacking']['challenge_subring_dimension']
        yield from [d,b,a['input_width'],a['output_rank'],dim,m['output_rank'],m['input_width'],
                    p['outer_slice_count'],o['log_basis_open'],o['num_digits_open'],o['num_digits_fold'],
                    car,car if h>=2 else 4*car,r['witness_chunk']['num_chunks'],
                    l['input_witness_len']*p['inner']['digits']['num_digits'],l['output_witness_len']]
        for i in range(b):
            mode=c['signs'][h].get(str(i))
            assert mode in ('negate','flip_except_first','alternate',None)
            for j in range(car):
                z=1 if j<31 else 2 if h==0 and j<41 else 0
                if mode=='negate' or (mode=='flip_except_first' and j) or (mode=='alternate' and j%2): z=-z
                yield z+2

def upper(x):
    return isqrt(ceil(x))+1

def certificate(rows):
    energy=[]; diag=[]; cross=0
    for line in rows:
        if line.startswith("pair "):
            _,i,j,e,f=line.split()
            if i==j:
                energy.append(int(e));diag.append(int(f))
            else:cross+=int(f)
    assert len(diag)==7
    a=F(12,25)
    d=[F(2*31*30*n,128*127) for n in diag]
    bias=[upper(t*(1/a-1)) for t in d]
    op=max(energy)+upper(sum(diag)+2*cross)
    eighth=180*128*2
    gap=31*sum(energy)-776026197
    var=ceil(sum(d)/a+4*(F(31,128)/a)**2*(cross+op*128*eighth))
    assert gap>sum(bias)
    markov=F(var+sum(bias[i]*bias[j] for i in range(7) for j in range(7) if i!=j),gap**2)
    cantelli=F(var,var+(gap-sum(bias))**2)
    assert markov<F(19702,10**6) and cantelli<F(18318,10**6)
    assert F(981682,10**6)**4096 > F(1,2**110)
    return dict(energies=energy,off=sum(diag),cross=cross,diagonal_losses=bias,
                op_sq_upper=op, var_upper=var, mean_lower=31*sum(energy)-sum(bias),
                centered_second_moment_upper_ppm=ceil(markov*10**6),
                cantelli_upper_ppm=ceil(cantelli*10**6),cantelli=str(cantelli))

def replay(c):
    assert __debug__
    src=(P/'sources/akita-types/src/field_reduction.rs').read_bytes()
    assert hashlib.sha256(src).hexdigest()=='cfeaebfbe4c82acc795e298a0a290f34a14c535a84ab04c4cf89a9bf5abb6ed6'
    start=src.index(b'pub fn pack_tensor_base_lift_i8_digits')
    end=src.index(b'/// Recover one ring-subfield inner product',start)
    with tempfile.TemporaryDirectory(dir=P) as tmp:
        where=Path(tmp)
        (where/'tensor.rs').write_bytes(src[start:end])
        (where/'model.rs').write_bytes((P/'model.rs').read_bytes())
        env=dict(os.environ,TMPDIR=tmp)
        subprocess.run(['rustc','--edition=2021','-C','opt-level=2','-C','overflow-checks=yes','model.rs'],env=env,cwd=tmp,check=True)
        out=subprocess.run(['./model'],cwd=tmp,text=True,check=True,capture_output=True,input=' '.join(map(str,stream(c)))).stdout
        observed = set(map(int,(where/'observed.txt').read_text().split()))
        return out,(where/'known.bin').read_bytes(),(where/'source.bin').read_bytes(),observed

def run():
    out,known,_,_=replay(read('reachability/coins.json'))
    digest=hashlib.sha256(known).hexdigest()
    result=certificate(out.splitlines())
    prior=read('reachability/check.json')
    assert digest==prior['digest']
    for k in ['off','cross']:
        assert result[k]==prior['independent'][k]
    assert sum(result['energies'])==prior['independent']['energy']
    return dict(digest=digest,trace=out.splitlines(),probability=result)
if __name__=="__main__":
    if not __debug__:raise RuntimeError("run with checks enabled")
    print(json.dumps(run(),indent=2))
