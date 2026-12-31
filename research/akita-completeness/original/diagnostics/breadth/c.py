from collections import Counter
from fractions import Fraction as _Q
from functools import cache
from math import comb, floor, gcd, prod

import numpy as np
from scipy.optimize import linprog

from law import _hi, _lo, _panel, _record, _signs


def _cantelli(mean, var, t):
    return _Q(var, var + (t-mean)**2) if t > mean else 1


@cache
def _moments(a):
    m = [1] + [0]*8
    for w in a:
        m = [sum(comb(2*k, 2*j)*m[j]*w**(2*k-2*j) for j in range(k+1)) for k in range(9)]
    return m


def _kernel(m, grid):
    v, d = m[1], m[2]-m[1]**2
    if d == 0:
        return int(v in grid)
    b = _Q(m[3]-v*m[2], d)
    r = m[4]-m[2]**2-b*b*d
    total = 0
    for z in grid:
        q = z*z-m[2]-b*(z-v)
        if r or not q:
            total += 1/(1+_Q((z-v)**2,d)+(q*q/r if r else 0))
    return total


def _dual(m, grid, threshold):
    scale = max(grid)
    moments = [_Q(y, scale**j) for j,y in enumerate(m)]
    rows = [[_Q(z**j, scale**j) for j in range(len(m))] for z in grid]
    goal = [int(z >= threshold) for z in grid]
    fit = linprog(np.array(moments,float), -np.array(rows,float), -np.array(goal), bounds=(None,None))
    if not fit.success:
        fit = linprog(np.array(moments,float), -np.array(rows,float), -np.array(goal), bounds=(-1000,1000))
    assert fit.success
    c = [_Q(float(x)).limit_denominator(10**6) for x in fit.x]
    deficit = max(g-sum(u*v for u,v in zip(row,c)) for g,row in zip(goal,rows))
    return deficit+sum(u*v for u,v in zip(moments,c))


def _wave(c, n):
    values = [1,c]
    while len(values) <= n:
        values.append(2*c*values[-1]-values[-2])
    return values


def _alias(a,t):
    period, p, q = 7, 3, 2
    total = sum(a)
    d = (total-t)//2
    mass = [1]+[0]*(period-1)
    for w in a:
        mass = [u*p**w + mass[(i-w)%period]*q**w for i,u in enumerate(mass)]
    return sum(_Q(mass[i%period],p**(total-i)*q**i) for i in range(d,max(-1,d-period),-1))/2**len(a)


def _compare(a,t):
    width = a[0]
    k,b = divmod(sum(a),width)
    v = [(width*(k-2*i)+s*b,comb(k,i)) for i in range(k+1) for s in (-1,1)]
    linear = min(_Q(sum(c*max(0,y-h) for y,c in v), 2**(k+1)*(t-h)) for h in range(t))
    jumps = {0:1}
    for w in a:
        d = width**2-w**2
        jumps = {i:2*d*jumps.get(i,0)+w*w*(jumps.get(i-1,0)+jumps.get(i+1,0))
                 for i in range(min(jumps)-1,max(jumps)+2)}
    cubic = min(_Q(sum(c*max(0,width*i-h)**3 for i,c in jumps.items()),
                   (2*width**2)**len(a)*(t-h)**3) for h in range(t))
    return linear,cubic


def _tilt(a, t, step):
    n = len(a)
    for z in (_Q(9,8),_Q(5,4),_Q(3,2),_Q(2)):
        w = [z**x for x in a]
        norm = prod(x+1/x for x in w)/(2**n*z**t)
        bias = [(x*x-1)/(x*x+1) for x in w]
        mean = sum(x*b for x,b in zip(a,bias))
        var = sum(x*x*(1-b*b) for x,b in zip(a,bias))
        cap = min(_Q(max(comb(k,j)*z**(x*(2*j-k)) for j in range(k+1)),(z**x+z**(-x))**k)
                  for x,k in Counter(a).items())
        tilted_tail = _cantelli(mean,var,t)
        yield (norm/(1+z**(-2*t)), norm*cap/(1-z**(-step)), norm*tilted_tail)


def _slices(a,t):
    n = len(a)
    width = sum(a)
    d = (width-t)//2
    v = sum(x*x for x in a)
    short = min(sum(comb(k,i)*comb(n-k,j) for i in range(k+1) for j in range(n-k+1)
                    if i*a[k-1]+j*a[-1] <= d) for k in range(1,n+1))
    layer = sum(comb(n,j)*_cantelli(_Q((n-2*j)*width,n),
                                    _Q(4*j*(n-j)*(n*v-width*width),n*n*max(1,n-1)),t)
                for j in range(n+1))
    return _Q(short,2**n),_Q(layer,2**n)


def _draw(a,t,m):
    width = sum(a)
    target = (width+t)//2
    d = min(10,target)
    f = [1]+[0]*d
    for w in a:
        f = [f[k]+sum(comb(w,j)*f[k-j] for j in range(k+1)) for k in range(d+1)]
    distinct = min(_Q(f[k],2**len(a)*comb(target,k)) for k in range(1,d+1))
    raw = [sum(comb(k,2*j)*width**(k-2*j)*m[j] for j in range(k//2+1)) for k in range(11)]
    counts = [comb(10,k)*sum(comb(10-k,j)*(2*width)**(10-k-j)*(-1)**j*raw[k+j]
                             for j in range(11-k)) for k in range(11)]
    assert min(counts)>=0 and sum(counts)==(2*width)**10
    repeated = min(_Q(sum(counts[k:]),sum(comb(10,j)*(width+t)**j*(width-t)**(10-j) for j in range(k,11)))
                   for k in range(1,11))
    return distinct,repeated


def _block(a,t):
    w,k = max(Counter(a).items(),key=lambda p:p[1])
    v = sum(x*x for x in a)-w*w*k
    return sum(comb(k,j)*_cantelli(w*(k-2*j),v,t) for j in range(k+1)) * _Q(1,2**k)


def _split(a,t):
    return min(_Q(sum(comb(len(a),j) for j in range(len(a)+1) if w*(len(a)-2*j)>=x),2**len(a))
               + _Q(sum((u-w)**2 for u in a),2*(t-x+1)**2)
               for w in set(a) for x in range(1,t+1))


@cache
def _tails(a, cut):
    width = sum(a)
    if width < cut:
        return [0]*20
    step = 2*gcd(*a)
    t = cut+(width-cut)%step
    grid = list(range(width,-1,-step))
    squares = [x*x for x in grid]
    bad = [x for x in grid if x>=t]
    m = _moments(a)
    v = m[1]
    q = _Q(t*t,2*v)
    cosh,mode,tilted_tail = map(min,zip(*_tilt(a,t,step)))
    c = _wave(1-_Q(4,width*width),width)
    jumps = _compare(a,t)
    tiers = _slices(a,t)
    draws = _draw(a,t,m)
    residual = _moments(a+a)
    far = min(_Q(residual[k],(t+x)**(2*k))/(1-_cantelli(-v,m[2]-v*v,-(x-1)**2))
              for k in range(1,9) for x in range(1,width+1) if (x-1)**2<v)
    central = min(_Q(width**(2*k)-sum(comb(k,j)*(-1)**j*width**(2*k-2*j)*m[j] for j in range(k+1)),
                     2*(width**(2*k)-(width*width-t*t)**k)) for k in range(2,9))
    return [
        min(_Q(m[k],2*t**(2*k)) for k in range(1,9)),
        _Q(_cantelli(v,m[2]-v*v,t*t),2),
        _Q(_kernel(m,[x*x for x in bad]),2),
        _Q(_dual(m[:7],squares,t*t),2),
        1/(1+q/256)**256,
        cosh,mode,tilted_tail,
        (1-prod(c[x] for x in a))/(2*min(1-c[x] for x in bad)),
        _alias(a,t),
        *jumps,*tiers,*draws,
        _block(a,t),_split(a,t),far,central
    ]


def _energy(a):
    gram = a.T@a
    n = gram.shape[0]
    poly = {0:int(gram.trace())}
    for i in range(n):
        for j in range(i):
            poly[1<<i | 1<<j] = 2*int(gram[i,j])
    square = Counter()
    for i,x in poly.items():
        for j,y in poly.items():
            square[i^j] += x*y
    moments = [1,poly[0],square[0],sum(square[i]*x for i,x in poly.items()),sum(x*x for x in square.values())]
    step = 2*gcd(*(v for i,v in poly.items() if i))
    top = sum(abs(v) for v in poly.values())
    threshold = min((_hi+1+(sum(row)-_hi-1)%(2*gcd(*row)))**2
                    for row in abs(a).tolist() if sum(row)>_hi)
    if not step:
        return int(poly[0]>=threshold)
    grid = list(range(sum(poly.values())%step,top+1,step))
    return _dual(moments,grid,threshold)


def _common(a):
    shared = np.all(a==a[0],axis=0)
    weights = Counter(abs(a[0,shared]).tolist())
    w,k = max(weights.items(),key=lambda p:p[1],default=(0,0))
    left = a[:,~(shared & (abs(a[0])==w))]
    total = 0
    for j in range(k+1):
        x = (k-2*j)*w
        upper = 0
        for row in left:
            u = tuple(sorted((abs(int(y)) for y in row if y),reverse=True))
            for t in (_hi+1-x,1-_lo+x):
                upper += _block(u,t) if u else int(t<=0)
        total += comb(k,j)*min(1,upper)
    return _Q(total,2**k)


_methods = [
    ("Even moment minimum","moments through order 16","power tails discard atom spacing"),
    ("Squared response Cantelli","second and fourth moments","vacuous near one standard deviation"),
    ("Christoffel atom sum","quadratic kernel in squared response","separate atom optima need not coexist"),
    ("Discrete polynomial dual","degree six in squared response","one LP per lattice and moment profile"),
    ("Subgaussian comparison","variance and rational exponential envelope","forgets finite support shape"),
    ("Symmetric exponential","product cosh transform","large overshoot price at extreme atoms"),
    ("Tilted modal bound","modal caps of equal weight subgroups","many small subgroups weaken the cap"),
    ("Tilted Cantelli","first two tilted cumulants","tilted variance can obscure overshoot"),
    ("One cosine barrier","product characteristic function","frequency limited by full support width"),
    ("Tilted cyclic sieve","seven weighted residue classes","low scores alias into the upper tail"),
    ("Majorized hinge","total and peak weight","extreme weight list increases convex costs"),
    ("Third power comparison","variance matched lazy jumps","large peak weight creates rare large jumps"),
    ("Two weight classes","ordered weights and binomial CDF","coarsening cheap flips overcounts"),
    ("Hamming layer moments","finite population variance","within layer skew is free"),
    ("Distinct unit draws","factorial moments of matched weight","long rows need high order draws"),
    ("Repeated unit vote","ten conditional Bernoulli trials","vote noise smooths the cut"),
    ("Equal block smoothing","one binomial group and residual variance","small modes leave large residuals"),
    ("Common weight perturbation","binomial center and residual second moment","centering and error can be dependent"),
    ("Independent copy gap","difference moments and reverse squared Cantelli","lower tail divisor small"),
    ("Central power deficit","bounded support and even moments","full width dilutes central concentration"),
    ("Total energy polynomial","Gram matrix and four energy moments","small total energy is too restrictive"),
    ("Common shift envelope","equal columns shared by every row","may lack any common column")
]


def _check(a):
    s = _signs()
    y = s@a.T
    truth = int(((y>=_lo)&(y<=_hi)).all(axis=1).sum())
    rows = np.unique(a,axis=0)
    cost = [0]*20
    oracle = 0
    for row in rows:
        weights = tuple(sorted((abs(int(h)) for h in row if h),reverse=True))
        size = 2**len(weights)
        response = s@row
        for t,z in ((_hi+1,response),(1-_lo,-response)):
            actual = int((z>=t).sum())
            oracle += actual
            for i,bound in enumerate(_tails(weights,t)):
                count = min(size//2,floor(size*bound))*(len(s)//size)
                assert actual <= count, (weights,t,i,actual,count)
                cost[i] += count
    if abs(rows).sum(axis=1).max()>_hi:
        cost.extend(floor(len(s)*p) for p in (_energy(rows),_common(rows)))
    else:
        cost.extend([0,0])
    assert all(x >= len(s)-truth for x in cost)
    result = [max(0,len(s)-x) for x in cost]
    assert len(result)==len(_methods) and max(result)<=truth
    return truth,oracle,cost,result


def _main():
    checks = [_check(a) for a in _panel().values()]
    for i,(name,stat,limit) in enumerate(_methods):
        counts = ','.join(str(pass_counts[i]) for _,_,_,pass_counts in checks)
        extra = sum(cost[i]-oracle for _,oracle,cost,_ in checks)
        gap = sum(truth-pass_counts[i] for truth,_,_,pass_counts in checks)
        note = f"pass {counts} gap {gap}"
        if i<20:
            note += f" excess {extra}"
        _record(f"c{i+1:02}",name,stat,"bound",note,limit)


if __name__ == "__main__":
    _main()
