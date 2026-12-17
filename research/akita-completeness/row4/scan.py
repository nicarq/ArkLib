from ten import *
print(bits(PRE),bits(END),bits(BAD),float(mod16()))
for n,b in [(4,22000000),(3,20800000),(2,19700000)]:
 for x in range(-5,1):
    v=evaluate(b+x*20000,n=n)
    print(b+x*20000,v['bits'],[r['bits'] for r in v['rows']])
    if x==-2:
        for row in v['rows']:
            if row['bits']<=180:print('  ',row['h'],row['mode'],row['endpoint_bits'],sorted(row['bands'],key=lambda b:b[-1])[:3])
