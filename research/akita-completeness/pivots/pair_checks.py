from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, prod
from windows import HERE, Q, available, tests

def rows(keep):
    assert 29 in keep
    groups = Counter()
    for w in tests():
        if w.output < 5 or w.source not in keep:
            continue
        assert min(w.physical()) >= 320
        index = 10*w.source + w.output
        row, column = divmod(3312+8*index,512)
        assert row in (8,10,11) and column%8==0 and column+8<=512
        groups[column//8] += 1
    return groups

def order(counts,need):
    k = max(i for i in range(len(counts)) if sum(counts[i:])>=need)
    assert sum(counts[k:])>=need and sum(counts[k+1:])<need
    return k

def digit_order(groups):
    weights = sorted([n for n in groups.values() for _ in range(8)],reverse=True)
    k = order(weights,17)
    assert 2**(512*sum(weights[:k])) * Q**256 * 2**512 <= 2 * Q**(16*sum(weights))
    return k

def whole_order(groups):
    return order(sorted(groups.values(),reverse=True),3)

def gate_bits(bins):
    assert set(bins.values()) <= {1,2}
    n = 8*len(bins)
    m = 8*sum(v==2 for v in bins.values())
    missing = sum(comb(m,i)*comb(n-m,j) for i in range(min(8,m)+1)
                  for j in range(17-2*i))
    bound = Fraction(2*missing,2**n)+Fraction(3,2**257)
    if bound >= 1:
        assert n == 32 and m==0
        return "interpolate"
    bits=n-(2*missing).bit_length()
    assert bound < Fraction(1,2**bits)
    return bits

def geometry():
    assert 2*2400*128 == 300*2048 and 8*512*128 == 256*2048
    assert all(16 <= ((9*512+j-3312)//8)//10 <= 22 for j in range(512))
    assert {divmod(3312+8*(290+a),512) for a in (7,8,9)} == {
        (11,56), (11,64), (11,72)}
    groups = rows({15,23,27,28,29})
    assert sum(groups.values())==19
    assert {c:m for c,m in groups.items() if m>1}=={9:2,59:2,61:2}
    assert whole_order(groups)==13 and digit_order(groups)==111
    matrix = {}
    for mask, pivot, opening in product(range(1,64), (False,True), (False,True)):
        labels = {b for b in range(800,806) if mask & (1 << (b-800))}
        keep = available(labels,pivot,opening)
        bins = rows(keep)
        left,right,pair = int(min(labels)<=802),int(805 in labels),int(pivot)*(1+int(opening))
        size = sum(bins.values())
        assert size==4+3*left+4*right+4*pair
        key=(left,right,pair)
        observation=(size,whole_order(bins),digit_order(bins),gate_bits(bins))
        assert matrix.setdefault(key,observation)==observation
    assert len(matrix)==12
    result=["L\tR\tP(1+E)\thigh_images\twhole_order\tdigit_order\tgate_bits"]
    result.extend("\t".join(map(str,(*key,*matrix[key]))) for key in sorted(matrix))
    return "\n".join(result)+"\n"

def arithmetic():
    m,s = Q**128,2**2048
    assert s**2 < 2*m and Fraction(3,4*s)<Fraction(1,2**2048)
    cap = 512*224*(11*31*16)**2
    assert cap==3414025043968 and cap<2**42
    assert 512*224*528**2==31973179392 and 512*224*16**2==29360128
    assert Fraction(1,2**128)+Fraction(1,2**370)+Fraction(3,4*s)<Fraction(1,2**127)

def admission():
    counts = [1]
    for w in [2]*24+[1]*104:
        tmp = counts+[0]*w
        for k,v in enumerate(counts):
            tmp[k+w] += v
        counts = tmp
    assert sum(counts)==2**128
    bad = sum(counts[:17])
    assert bad == sum(comb(24,i)*comb(104,j) for i in range(9) for j in range(17-2*i))
    assert 2*bad==12165710079094519162
    eps = Fraction(3,4*2**256)
    gate = Fraction(2*bad,2**128)+2*eps
    assert gate < Fraction(1,2**64)
    for degree in range(14):
        for previous in range(degree+1):
            doubles = previous
            singles = degree-previous
            hidden = sum(comb(24-doubles,i)*comb(104-singles,j)
                         for i in range(9) for j in range(17-2*i))
            assert Fraction(2*hidden,2**(128-degree))+2*eps < 2**degree*Fraction(1,2**64)
        assert (2**32-1)*2**degree*gate < Fraction(1,2**(32-degree))
    print(f"{bad} unconstrained terms out of 2^128, gate error below 2^-64.")
    for index in range(6):
        for bits in product((0,1),repeat=index):
            lhs = prod(1-v for v in bits)
            rhs = sum(prod(-v if chosen else 1 for v,chosen in zip(bits,b,strict=True))
                      for b in product((0,1),repeat=index))
            assert lhs==rhs
            lhs = prod(bits)*2**index
            rhs = sum(prod(2*v-1 if chosen else 1 for v,chosen in zip(bits,b,strict=True))
                      for b in product((0,1),repeat=index))
            assert lhs==rhs

def smallest():
    points = (1,2,3,4,6,9,12,15,18,21,24,27,29,30,31,32)
    def interpolate(x):
        return sum((-1)**i * prod(Fraction(x-j,t-j) for j in points if t!=j)
                   for i,t in enumerate(points))
    scale = interpolate(0)+1
    assert scale==Fraction(486776,2275)
    values = [interpolate(x)/scale for x in range(33)]
    assert max(abs(v-int(i==0)) for i,v in enumerate(values))==1/scale
    budget = 0
    for k in range(33):
        if k<=15:
            budget += abs(values[0])*comb(32,k)
        else:
            assert not any(values)
        values = [b-a for a,b in zip(values,values[1:])]
    assert 2/scale+budget*Fraction(3,4*2**256)<Fraction(94,10000)
    print("Single-row interpolation error below 0.0094.")

def toy():
    m = 3
    letters = range(m)
    inputs = list(product(letters,repeat=3))
    keys = list(product(letters,repeat=6))
    outputs = list(product(letters,repeat=2))
    def outputs_at(h,u):
        return tuple(sum(h[3*r+i]*u[i] for i in range(3))%m for r in range(2))
    squares = absolute = restricted = hits = 0
    for h in keys:
        loads = Counter(outputs_at(h,u) for u in inputs)
        differences = [loads[y]-m for y in outputs]
        squares += sum(d*d for d in differences)
        absolute += sum(abs(d) for d in differences)
        if h[:3]==h[3:]:
            hits += 1
            restricted += sum(abs(d) for d in differences)
    assert squares==len(keys)*m**3-len(keys)*m
    average = Fraction(absolute, 2*len(keys)*m**3)
    reached = Fraction(restricted, 2*len(keys)*m**3)
    conditional = Fraction(restricted, 2*hits*m**3)
    assert reached <= average < Fraction(3,8) < conditional
    print(f"Small field, average TV {average}, reached mass {reached}, conditional TV {conditional}.")

if __name__=="__main__":
    arithmetic()
    admission()
    smallest()
    toy()
    result = geometry()
    assert (HERE / "orders.tsv").read_text()==result
    print("Checked all 12 cases and the normalized moment bound.")
