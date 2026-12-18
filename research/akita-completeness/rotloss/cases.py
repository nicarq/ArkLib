from array import array
from hashlib import sha256
from pathlib import Path
from layout import Q, ROOT

ONE = (1,0,0,0)


def mul(u,v,alpha):
    z = [0]*4
    for i,a in enumerate(u):
        for j,b in enumerate(v):
            z[(i+j)%4] += a*b*(1 if i+j<4 else alpha)
    return tuple(x%Q for x in z)


def power(u,n,alpha):
    r = ONE
    while n:
        if n%2:
            r = mul(u,r,alpha)
        u = mul(u,u,alpha)
        n //= 2
    return r


def roots(alpha):
    assert alpha**2%Q==Q-1 and Q**4%15==1
    for h in range(1,100):
        z = power((h,1,0,0),(Q**4-1)//15,alpha)
        if power(z,3,alpha)!=ONE and power(z,5,alpha)!=ONE:
            assert power(z,15,alpha)==ONE
            return [power(z,k,alpha) for k in range(15)]
    raise ArithmeticError("missing primitive root")


def rank(digits,alpha):
    def nonzero(z):
        coeffs = [power(z,j,alpha) for j in range(15)]
        for t in range(2):
            for b in range(256):
                value = [0]*4
                for j in range(15):
                    start = (2*j+t)*2048+b
                    a = [digits[start+256*i]+alpha*digits[start+256*i+1024] for i in range(4)]
                    value = [(x+y)%Q for x,y in zip(value,mul(coeffs[j],a,alpha),strict=True)]
                if any(value):
                    return True
        return False
    return sum(nonzero(z) for z in roots(alpha)[1:])


def check():
    ii = pow(2,(Q-1)//4,Q)
    assert ii*ii%Q==Q-1
    alpha = [ii,Q-ii]
    for a in alpha:
        assert rank([1]*(30*2048),a)==0
        assert rank([1]+[0]*(30*2048-1),a)==14
    prior = (ROOT/"shortspan/cases.log").read_text()
    for case in ("constant","alternating","field","repeat","two","separate","rank56"):
        raw = Path(case+".source").read_bytes()
        assert len(raw)==30*1024*128 and sha256(raw).hexdigest() in prior
        width = 128*128
        rows = [raw[15808*128+i*width:15808*128+(i+1)*width] for i in range(60)]
        if case in ("constant","alternating","field"):
            period = array("b",Path(case+".period").read_bytes())
            assert len(period)==2048*30 and min(period)>=-4 and max(period)<=3
            assert all(row==rows[i%15] for i,row in enumerate(rows))
            ranks = [rank(period,a) for a in alpha]
            assert min(ranks)>=8
            print(case,"nonconstant response ranks",*ranks)
        elif case in ("repeat","two"):
            changed = [i for i in range(60) if rows[i]!=rows[i%3]]
            assert changed == ([] if case=="repeat" else [33])
            print(case,"distinct early rows and exceptions",len(set(rows)),changed)
        traces = [int(line.split()[1]) for line in Path(case+".trace").read_text().splitlines()]
        assert len(traces)==512 and max(traces)<=8*((44*126976)**2//9)
        assert f"{case} {max(traces)} " in prior
        print(case,"largest trace",max(traces))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check()
