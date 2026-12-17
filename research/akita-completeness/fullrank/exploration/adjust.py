from pricing import *
from math import log
def ln(x):return log(x.numerator)-log(x.denominator)
for n in [1,3,4]:
 for a in [3]:
    res=[]
    for i in range(60,141,5):
        c,base,rate,k=components(n,a,142,16,i,8,0)
        res.append((round((i*float(24988000-49152-1100000000*rate-base)*1e-6-ln(c))/log(2)+142-12,3),i))
    print(n,sorted(res,reverse=True)[:5],flush=True)
