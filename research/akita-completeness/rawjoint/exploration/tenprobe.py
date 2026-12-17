import sys
sys.path.insert(0,'.')
from ten_joint import *
peak=0
for *args,m in cases():
 i,tilt,mgf,slope,fixed=row(*args)
 peak=max(slope,peak)
print('peak',float(peak),flush=True)
price=F(ceil(peak*10**6),10**6)
for k in (21950000,22000000,22050000,22100000):
 print(evaluate(k,price),evaluate(k+2080000,price,1),flush=True)
