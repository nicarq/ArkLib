from math import ceil
from itertools import product
import numpy as np
from scipy.optimize import linprog
from tail import value
from charges import N, K, R, c, verify


def propose(m,e,projected):
    y,x = np.meshgrid(np.arange(0,86,.60),np.linspace(-7.52,7.52,26))
    y,x = y.ravel(),x.ravel()
    energy = (e+round(g*1000) for g in x+y)
    target = np.array([min(N,value(m,t)*N/K) for t in energy])
    basis = np.column_stack((np.ones_like(y),x,y*y,x*x,y**4,np.zeros_like(y)))
    z = np.arange(-10,180,.25)
    v = np.array([c.ceiling_at(6*(e+round(g*1000))-m*R,6-m)*N/K for g in z])
    stop = np.argmax(v>N)
    slope = np.r_[0,4*np.diff(v[:stop+1])]
    intercept = v[:stop+1]-slope*z[:stop+1]
    basis = np.vstack([basis,[1,-7.52,0,7.52**2,0,0]])
    target = np.r_[target,v[0]]
    for _ in range(20):
        fit = linprog([1,.75,2.1,8.9,535 if projected else 340,.0016],-basis,-target,
                      bounds=[(0,None)]*5+[(.1,None)],method="highs")
        assert fit.success
        _,b,cost,d,f,h = fit.x
        u = np.clip((slope-b)/(2*d),-7.52,7.52)
        lo,hi = np.zeros_like(u),np.full_like(u,2000.)
        for _ in range(36):
            mid = (lo+hi)/2
            small = 2*cost*mid+4*f*mid**3<slope
            lo,hi = np.where(small,mid,lo),np.where(small,hi,mid)
        high = (slope/(4*h))**(1/3)
        rows = np.column_stack((np.ones_like(u),u,mid**2,u**2,mid**4,high**4))
        goal = intercept+slope*(u+mid+high)
        need = goal>rows@fit.x+1e-6
        if not need.any():
            break
        basis,target = np.vstack([basis,rows[need]]),np.r_[target,goal[need]]
    return tuple(max(1,ceil(x*10**8)) for x in (b,cost,d,f,h))


if __name__=="__main__":
    verify()
    for projected,m in product((0,1),range(1,5)):
        for e in range(42000,52001 if projected else 46501,250):
            print(projected,m,e,*propose(m,e,projected))
