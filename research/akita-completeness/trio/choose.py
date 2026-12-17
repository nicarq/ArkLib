from explore import M,calc,row,ln2,log,lru_cache
cases=[(2,102,414),(4,202,862),(8,300,2800)]
@lru_cache(None)
def tc(i):
    t=i/1e6
    return min((M(8,t)+calc(*cases[2],t)+2*l/100*calc(*cases[0],t*100/l)+(100-2*l)/100*calc(*cases[1],t*100/(100-2*l)),l) for l in range(20,43))
def run(ns,loss,goal):
    def group(i,l):
        h,l8=tc(i)
        t=i/1e6
        a=l/100
        h2=sum(M(1,t*(1-a)/a*b)/b+{1:.1,2:16*log(1.125),8:16*log(1.5)}[b] for b in ns)
        delta=goal-(24+len(ns))*115808-(3-len(ns))*344960
        return ((1-a)*(delta*t-h)-a*h2)/ln2+loss-1,i,l,l8
    print(ns,loss,max(group(i,l) for i in range(100,900,4) for l in range(5 if ns else 0,60 if ns else 1)))
if __name__=='__main__':
    for c in cases:print(c,row(*c))
    for ns,loss in [([2,2,1],0),([8,2,1],59),([8,8,1],123),([8,1],122),([2,1],123),([1],181)]:run(ns,loss,3740000)
    run([],0,3255000)
