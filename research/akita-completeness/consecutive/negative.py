import gzip
from witness import base,Path,old,integer,parts,center,planes,certificate,array
from run_cases import write_input
def delta_change(p,v):
    d=array('q',[0])*(66*2048)
    for j,w in v.items():
        start=2048+128*j
        d[start:start+128]=array('q',w)
    z=sum(integer(a)*integer(b) for a,b in zip(parts(p,256),parts(d,256),strict=True))
    return old.terms(z,256)
for t in range(8):
    write_input(t,0)
    u=array('I',Path('fixture').read_bytes())
    cells=[tuple(map(int,l.split())) for l in Path('root').read_text().splitlines()]
    digits=array('b')
    for b in range(128*t+29,128*t+35):
        rows=[(k,s) for a,k,s in cells if a==b]
        values=[center(sum(s*u[2048*k+i] for k,s in rows)) for i in range(2048)]
        digits+=planes(values,8,11,256)
    proof=gzip.decompress((base/f'certificates/case{t}.gz').read_bytes()).decode()
    selected={kind:v for kind,i,v in certificate(proof) if i==0 and kind in ('right','corrected')}
    uncorrected=delta_change(digits,selected['right'])
    corrected=delta_change(digits,selected['corrected'])
    assert any(uncorrected) and not any(corrected)
    print('Bucket',t,'B0 coefficients changed before and after correction',sum(bool(x) for x in uncorrected),0)
