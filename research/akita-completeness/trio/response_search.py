from explore import *
import sys
sys.path.insert(0,'../images')
from scan import mgf,grid,mass
from choose import cases
conditions=[((2,2,1),0),((8,2,1),60),((8,8,1),124),((8,1),123),((2,1),123),((1,),183)]
@lru_cache(None)
def images(t):
    return M(4,t)+calc(*cases[0],t)+.02
@lru_cache(None)
def part(shape,t):
    return sum(M(1,t*b)/b+{1:.1,2:16*log(1.125),8:16*log(1.5)}[b] for b in shape)
def opt(sh,loss,goal=14740000):
    def point(b):
        def v(i,w,x):
            t=i/1e6
            if t*(1-w-x)/x>.0014:return (-1e4,0,0,0)
            p=(1-4*x-w)
            s=t*(1-w-x)
            diff=goal-9805824-(24+len(sh))*115808-(3-len(sh))*344960
            g=(1-w-x)*512*mgf(b,i)
            L=g+x*4*images(s/x)+w*part(sh,s/w)
            return .9*(s*diff-L)/ln2+mass(b)+loss-14,i,round(w,2),round(x,2)
        return max(v(i,j/100,k/100) for i in range(55,245,5) for j in (4,6,8,10,12,15,18,21,24,28) for k in [10,13,16,18,20,22,23,24] if j+4*k<=100)
    return sorted((point(b),b) for b in grid)
if __name__=='__main__':
 for sh,loss in conditions:
    print(sh,opt(sh,loss)[:2])
