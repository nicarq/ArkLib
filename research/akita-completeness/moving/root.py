from hashlib import shake_256
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'denseb'))
sys.path.insert(0,str(here.parent/'selectors'))
from masks import challenges
from tape import tape
from point import stream
def placement(key,n=6):
    if key=='old':
        return [(b,43*r,1) for r in range(4,60) for b in ([327,492,703,891,1010,359][(r-4)%6],)]
    s=shake_256(b'fp32-n30/placement/'+str(key).encode('ascii')).digest(4096)
    source=iter(int.from_bytes(s[i:i+4],'little') for i in range(0,len(s),4))
    def draw(m):
        while True:
            x=next(source)
            if x<2**32//m*m:return x%m
    live=[]
    while len(live)<n:
        b=draw(1024)
        if b not in live:live.append(b)
    occupied=set()
    entries=[]
    for r in range(56):
        b=live[r%n]
        k=draw(2560)
        while (b,k) in occupied:k=draw(2560)
        occupied.add((b,k))
        entries.append((b,k,1-2*draw(2)))
    return entries
def emit(root):
    Path('root').write_text(''.join(f'{b} {k} {v}\n' for b,k,v in root))
def instance(k,rootkey=None,n=6):
    emit(placement(k if rootkey is None else rootkey,n))
    for name,fn in [('points',stream),('masks',challenges),('fixture',tape)]:Path(name).write_bytes(fn(k))
if __name__=='__main__':
    instance(int(sys.argv[1]),*(sys.argv[2:]))
