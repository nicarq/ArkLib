import sys;sys.path.insert(0,'.')
from ten_joint import *
from math import log
def one(i,j):
    b=t.r.grid[j];t.tilt=lambda *args:i
    row.cache_clear()
    i,tilt,mgf,slope,fixed=row(4,1,0,0,0,j,b)
    u=up(mgf*expu(tilt*(fixed-21950000)))
    m=0 if j==0 else t.r.grid[j-1]
    charge=t.transfer(u)*pow2(-m)*4096
    return round(-log(float(charge),2),2)
for j in [0,1,2,5,9]:
 print(j,max((one(i,j),i) for i in range(136,247,5)),flush=True)
