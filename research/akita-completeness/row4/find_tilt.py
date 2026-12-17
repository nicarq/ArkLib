from ten import *
for n,limit in [(4,21950000),(3,20750000),(2,19640000)]:
    for h,mode,e,extra,p11 in cases():
        i=old_tilt(16,h,0,mode,e,extra)
        vals=[]
        for k in range(i-48,i+17,8):
            t,baseline,v=moment(16,h,mode,k,e,extra,p11,n)
            cost=transfer(up(v*expu(-t*(limit-baseline))))*pow2(12-e)
            vals.append((bits(cost),k))
        print(n,h,mode,e,max(vals),[v[0] for v in vals])
