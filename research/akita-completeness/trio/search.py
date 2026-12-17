from response_search import *
@lru_cache(None)
def estimate(b,sh,loss,goal):
    def v(i,w,x):
        t=i/1e6
        if t*(1-w-x)/x>.00115:return (-1e4,0,0,0)
        p=1-4*x-w
        s=t*(1-w-x)
        diff=goal-9805824-(24+len(sh))*115808-(3-len(sh))*344960
        g= (1-w-x)*304*mgf(b,i)+(1-w)*208*mgf(b,round(s*1e6/(1-w)))
        L=g+x*4*images(s/x)+w*part((1,),s/w)+p*part(sh[:-1],s/p)
        return .9*(s*diff-L)/ln2+mass(b)+loss-14,i,round(w,2),round(x,2)
    return max(v(i,j/100,k/100) for i in range(90,225,4) for j in (2,3,4,5,6) for k in [11,12,13,14,15,16,17,18,19,20,21] if j+4*k<100)
if __name__=='__main__':
 for goal in (14200000,14250000,14300000):
    for sh,loss in conditions[:1]:
        print(goal,sh,sorted((estimate(b,sh,loss,goal),b) for b in grid)[:6])
