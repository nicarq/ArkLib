import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

N=1024
folder=Path(__file__).resolve().parent
def stream(seed,domain,n):
    return hashlib.shake_256(b'fp32-n30/law/1/'+domain+seed).digest(n)
def draw(engine,branch,work,seeds,dump):
    label=['repeated','distinct'][branch]
    file=work/(label+'.csv')
    command=[engine,str(branch),str(len(seeds)//32)]
    if dump:
        (work/label).mkdir()
        command.append(str(work/label))
    with file.open('wb') as out:
        with subprocess.Popen(command,stdin=subprocess.PIPE,stdout=out) as p:
            for i in range(0,len(seeds),32):
                seed=seeds[i:i+32]
                p.stdin.write(stream(seed,b'images',4*(640*(24+branch)+32)))
                p.stdin.write(stream(seed,b'nonce',4096*17*12))
            p.stdin.close()
            assert p.wait()==0
    return file

if __name__=='__main__':
    engine=Path(sys.argv[1]).resolve()
    mode=sys.argv[2]
    f=folder/'seeds.bin'
    if mode=='new':
        with f.open('xb') as fp:
            fp.write(os.urandom(2*32*N))
    data=f.read_bytes()
    assert len(data)==64*N and len(set(data[i:i+32] for i in range(0,len(data),32)))==2*N
    if mode=='audit':
        for b in (0,1):
            draw(engine,b,Path(sys.argv[3]),data[b*N*32:b*N*32+32],True)
    else:
        assert mode in ('new','replay')
        with tempfile.TemporaryDirectory(dir=folder) as d:
            for b in (0,1):
                file=draw(engine,b,Path(d),data[b*N*32:(b+1)*N*32],False)
                if mode=='new':
                    with (folder/file.name).open('xb') as fp:
                        fp.write(file.read_bytes())
                else:
                    assert (folder/file.name).read_bytes()==file.read_bytes()
                print('checked',file.name,N,flush=True)
