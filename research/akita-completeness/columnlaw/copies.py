"""L2 response energy when the cells of one pair are copies of a uniform cell.

Run in a directory staged by slices/reconstruct.sh. Needs numpy.
Floating point: a measurement, not a certificate.
"""
import numpy as np, re
from pathlib import Path
src=(Path(__file__).resolve().parent/"filler.py").read_text()
head=src.split('src=np.fromfile')[0]
exec(head)
C=supports(30000)
def run(label,cells):
    z=np.rint(C@matrix(cells).T); x,y,h=digits(z)
    L=(x*x*w).sum(1); M=(y*y*w).sum(1); H=(h*h*w).sum(1); T=L+M+H
    print(f"{label:44s} low {L.mean():7.0f}±{L.std():5.0f} mid {M.mean():7.0f}±{M.std():5.0f} high {H.mean():6.0f} | total mean {T.mean():7.0f} sd {T.std():5.0f} 4th-norm {((T-T.mean())**4).mean()**.25:6.0f} max {T.max():7.0f}")
u=lambda: rng.integers(-8,8,n)
for trial in range(2):
    v0,v1,a,b=u(),u(),u(),u()
    mk=lambda f: np.stack([np.stack([f(bk,0),f(bk,1)]) for bk in range(blocks)])
    run("independent uniform cells (reference)",mk(lambda bk,i:u()))
    run("one cell copied in all 30 blocks",mk(lambda bk,i:(v0,v1)[i]))
    run("copied in 29 blocks, one block zero",mk(lambda bk,i:(v0,v1)[i]*(bk>0)))
    run("copies with alternating sign",mk(lambda bk,i:(v0,v1)[i]*(1-2*(bk%2))))
    run("two cells alternating by block",mk(lambda bk,i:((v0,v1),(a,b))[bk%2][i]))
    run("copied in 15 blocks, rest zero",mk(lambda bk,i:(v0,v1)[i]*(bk<15)))
    run("copied in 4 blocks, rest zero",mk(lambda bk,i:(v0,v1)[i]*(bk<4)))
    run("copied in 2 blocks, rest zero",mk(lambda bk,i:(v0,v1)[i]*(bk<2)))
    run("3 distinct cells each copied 10 times",mk(lambda bk,i:((v0,v1),(a,b),(v1,a))[bk%3][i]))
    run("copies of a cell with entries 8*{0,1}",mk(lambda bk,i:8*(np.abs((v0,v1)[i])%2)))
