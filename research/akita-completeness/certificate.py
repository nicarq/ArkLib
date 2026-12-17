"""Exact inequalities for the two Akita filters, including the Appendix H dual."""
import json
from pathlib import Path
from fractions import Fraction as F
from math import comb, lcm
from moments import low


def cheb_to_power(coeff, width):
    """Evaluate sum r_j T_j(2x/width-1) as coefficients in increasing powers of x."""
    previous,current = [F(1)], [F(-1),F(2,width)]
    poly = [F(0)]*len(coeff)
    poly[0] = coeff[0]
    for r in coeff[1:]:
        following = [F(0)]*(len(current)+1)
        for k,c in enumerate(current):
            poly[k] += c*r
            following[k] -= 2*c
            following[k+1] += F(4,width)*c
        for k,c in enumerate(previous):
            following[k] -= c
        previous,current = current,following
    return poly


def nonnegative(poly,left,right):
    """Prove nonnegativity on [left,right] by exact Bernstein subdivision."""
    n = len(poly)-1
    q = [(right-left)**i*sum(c*comb(j,i)*left**(j-i)
         for j,c in enumerate(poly) if j>=i) for i in range(n+1)]
    bern = [sum(q[k]*F(comb(i,k),comb(n,k)) for k in range(i+1)) for i in range(n+1)]
    den = lcm(*(b.denominator for b in bern))
    def split(row,depth):
        if min(row) >= 0:
            return 1
        if depth >= 24 or min(row[0],row[-1]) < 0:
            raise ValueError("Nonnegativity certificate failed")
        lower,upper = [],[]
        for k in range(n+1):
            lower.append(row[0] << (n-k))
            upper.append(row[-1] << (n-k))
            row = [a+b for a,b in zip(row,row[1:])]
        return split(lower,depth+1)+split(upper[::-1],depth+1)
    return split([int(b*den) for b in bern],0)


def profile(d):
    if d == 64:
        return (11,18,600,F(15,16),62,F(23491,100000),F(187,100000))
    if d == 128:
        return (0,13,351,F(2),110,F(48027,100000),F(91,100000))
    raise ValueError(d)


def check_dual(d,m,cert):
    b,R,h,_,k,alpha,_ = profile(d)
    a=31
    B=(a+2*b)**2
    fc=cert["fixed_point_containment"]
    assert (fc["fractional_bits"],fc["root_coordinate_error_units"],
            fc["runtime_strict_threshold"],fc["rounding_margin_units"]) == (48,4,R,h)
    assert 8*(4*(a+2*b))**2 < h*h and h < R*2**48
    assert m[0] == comb(d,a)*comb(d-a,b) and len(m) == k+1
    assert m[1] == m[0]*(a+4*b)
    for i in range(31):
        if F(m[i],m[0]) != F(cert["moments_M0_to_M30"][str(i)]):
            raise ValueError(f"Spectral moment mismatch at {i}")
    dual=cert["dual_poly"]
    assert dual["basis"]=="shifted_Chebyshev" and dual["degree"]==30
    power=cheb_to_power([F(dual["coeffs_r0_to_r30"][str(i)]) for i in range(31)],B)
    pieces=nonnegative(power,F(0),F(B))
    tail=(R-F(h,2**48))**2
    assert tail==F(fc["certified_tail_start_sq"])
    pieces_tail=nonnegative([power[0]-1]+power[1:],tail,F(B))
    mass=sum(c*z for c,z in zip(power,m))/m[0]
    assert mass==F(cert["claimed"]["q1_star"])
    lower=1-d//2*mass
    assert lower>alpha and lower*m[0]*2**(a+b)>=2**128
    return lower,pieces,pieces_tail


def check(d,m,upper,bandwidth=5120):
    b,R,h,L,k,alpha,ceiling=profile(d)
    cert=json.loads(next(Path("refs").glob(f"cert_d{d}_*.json")).read_text())
    floor,first,second=check_dual(d,m,cert)
    low_part=low(m,R,L,bandwidth)
    kernel=F(26,100*R)*(F(3*bandwidth,8)-F(10,R))-F(h,2**48)*bandwidth**3/24
    assert kernel>0 and low_part>0 and upper>0
    beta=(low_part+upper)/kernel
    excess=d//2*beta/alpha
    if not excess<ceiling:
        raise ValueError("Relative error budget exceeded")
    values={"alpha":floor,"low":low_part,"high":upper,"kernel_floor":kernel,
            "one_frequency":beta,"excess":excess,"multiplier":(31+4*b)*(1+excess)}
    return {"bernstein_leaves":[first,second],"bandwidth":bandwidth,
            "rational":{k:str(v) for k,v in values.items()},
            "display":{k:float(v) for k,v in values.items()}}


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without Python optimization")
    m=json.loads(Path("results/moments.json").read_text())
    upper=json.loads(Path("results/fourier.json").read_text())
    print(json.dumps({d:check(d,m[str(d)],F(upper[str(d)]["upper"])) for d in [64,128]},indent=2))
