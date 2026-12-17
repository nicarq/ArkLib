from report import *

def uniform(table,h):
    halves=[]
    for n in range(6):
        cost=h-n*4816
        assert cost>=0
        halves.append(all_moments([(n,cost)]*8,table,32))
    best,a,b=max((sum(comb(32,j)*x[j]*y[32-j] for j in range(33)),a,b)
                 for a,x in enumerate(halves) for b,y in enumerate(halves[:a+1]))
    return a,b,min(F(1),F(32*ceil_root(best,32),SCALE))

if __name__=="__main__":
    table=tuple(read_prices())
    print("ceiling\tworst_n\tworst_m\tnorm32_ppm\tbits_32")
    for h in (35000,36000,37000,38000,39000,40000,41000,42000,42500,43000,44000,45000,45500,46000):
        n,m,total=uniform(table,h)
        print(h,n,m,ppm(total),bits(total**32),sep="\t",flush=True)
