from collections import Counter
from functools import cache
from itertools import permutations, product
from math import comb

import numpy as np

from law import _digit, _hi, _lo, _matrix, _pack, _record, _signs, _worlds


def _digits(y):
    mid = (y + 8)//16
    return np.stack((_digit(y), _digit(mid), (mid + 8)//16), axis=2)


def _grid(d, offset):
    cells = d.reshape(len(d), 3, 4, 4)
    return np.concatenate((cells, np.broadcast_to(offset, (len(d), 1, 4, 4))), axis=1)


def _rows(packed):
    return np.stack([_matrix(x) for x in packed])


@cache
def _outside(weights, gap, lower=_lo):
    size = sum(weights)
    counts = np.array([1])
    for x in weights:
        z = np.zeros(len(counts)+2*x, dtype=np.int64)
        z[:len(counts)] = counts
        z[2*x:] += counts
        counts = z
    return sum(int(c) for i,c in enumerate(counts) if i-size < lower+gap or i-size > _hi-gap)


def _sites(rows, gap=0):
    shape = rows.shape[:-1]
    gaps = np.broadcast_to(gap, shape).ravel()
    letters = np.sort(abs(rows),axis=-1).reshape(-1,8).tolist()
    return np.array([_outside(tuple(a), b) for a,b in zip(letters,gaps.tolist())]).reshape(shape)


def _charge(sites):
    return np.minimum(256, np.maximum(0, 40*sites.sum(1)-39*256))


def _orbits(v):
    classes = Counter(min(tuple(x),tuple(-x)) for x in v.T)
    raw = np.zeros((1,16),dtype=np.int64)
    counts = np.ones(1,dtype=np.int64)
    for x,k in classes.items():
        if any(x):
            raw = (raw[:,None,:] + np.outer(2*np.arange(k+1)-k,x)).reshape(-1,16)
            counts = np.outer(counts,[comb(k,i) for i in range(k+1)]).ravel()
        else:
            counts *= 2**k
    return raw, counts


def _rank(bits):
    span = {0}
    for row in bits:
        x = sum(int(bit)<<k for k,bit in enumerate(row))
        span |= {b^x for b in span}
    return len(span).bit_length()-1


def _conditional_pairs(v, raw):
    maximum = 0
    for j in range(4):
        a,b = v[4*j+1],v[4*j+3]
        common = (a!=0)&(b!=0)
        maximum = max(maximum,int(common.sum()))
        states = Counter()
        for s in product((-1,1),repeat=common.sum()):
            x,y = (sum(s*r[common]) for r in (a,b))
            laws = []
            for r,u in ((a,x),(b,y)):
                hist = Counter({u:1})
                for z in r[~common]:
                    if z:
                        hist = Counter({k:hist[k-z]+hist[k+z] for i in hist for k in (i-z,i+z)})
                laws.append(hist)
            for h in laws[0]:
                for k in laws[1]:
                    states[h,k] += laws[0][h]*laws[1][k] * 2**sum((a==0)&(b==0))
        assert states == Counter(map(tuple,raw[:,j,[1,3]]))
    return maximum


def _dependent(a,b):
    n = len(a)
    left,right,both = Counter(a),Counter(b),Counter(zip(a,b))
    return any(c*n != left[x]*right[y] for (x,y),c in both.items())


def _allocate(col):
    limit = 39*32
    values = np.arange(limit+1)
    room = values[:,None]-values
    best = np.full(limit+1,1<<30)
    best[0] = 0
    choices = []
    for c in col.T:
        cost = (5*c[:,None]-values).clip(0,32).sum(0)
        tries = np.where(room>=0, best[room]+cost, 1<<30)
        best = tries.min(1)
        choices.append(tries.argmin(1))
    balance = limit
    bill = np.zeros(len(col),dtype=np.int64)
    for c,rule in zip(col.T[::-1],reversed(choices)):
        t = rule[balance]
        bill += (5*c-t).clip(0,32)
        balance -= t
    assert balance==0 and int(bill.sum())==best[limit]
    return 8*bill


def _screen(w):
    v = _matrix(w.x)
    raw = w.raw.reshape(-1,4,4)
    ok = w.ok
    y = raw[ok]
    d = _digits(y)
    lo,mid,high = d.transpose(2,0,1,3)
    packed = _pack(_grid(d,w.offset))
    rows = _rows(packed)
    assert np.array_equal(rows, w.cube[ok])
    sites = _sites(rows)
    base = _charge(sites)
    hits = w.pass3[ok].sum(1)
    truth = np.maximum(0,256-40*hits)
    assert np.all(sites.sum(1) >= 256-hits)
    assert np.all(base>=truth)
    assert np.all((base==256)|(base==0))
    out = {}

    def _bound(i,price):
        assert np.all((price>=truth)&(price<=256))
        out[i] = int(price.sum())

    z,counts = _orbits(v)
    assert sum(counts)==256
    assert Counter(map(tuple,w.raw)) == Counter(k for k,n in zip(map(tuple,z),counts) for _ in range(n))
    good = ((-150<=z)&(z<=126)).all(1)
    group = _rows(_pack(_grid(_digits(z[good].reshape(-1,4,4)),w.offset)))
    assert counts[good] @ _charge(_sites(group)) == base.sum()
    out[1] = len(z)

    bits = (_signs()+1)//2
    assert np.all(v%6==0)
    b = v.T//2
    rank = _rank(b%2)
    phase = (w.raw+v.sum(1))//4
    assert np.array_equal(phase%2,bits@b%2)
    assert set(Counter(map(tuple,phase%2)).values()) == {256//2**rank}
    out[2] = rank

    carry = bits@(b//2)
    for i in range(8):
        for j in range(i):
            carry += np.outer(bits[:,i]*bits[:,j], (b[i]%2)*(b[j]%2))
    low = _digit(-v.sum(1)+4*((bits@b%2)+2*(carry%2)))
    assert np.array_equal(low,_digit(w.raw))
    out[3] = len(set(map(tuple,low)))

    lifts = np.arange(-150,127,6)
    assert len(set(lifts%256))==len(lifts)
    decoded = dict(zip(lifts%256,lifts))
    coarse = np.vectorize(decoded.__getitem__)((lo+16*mid)%256)
    assert np.array_equal(coarse,y)
    out[4] = int((high!=0).sum())

    l,m,h = _digits(raw[:128]).transpose(2,0,1,3)
    t = -m+(l==-8)
    mirror = np.stack((_digit(-l),_digit(t),-h+(t+8)//16),axis=2)
    assert np.array_equal(mirror,_digits(raw[128:][::-1]))
    out[5] = int((mirror != -_digits(raw[:128])).any(axis=(1,2,3)).sum())

    plane = _pack(d)
    carry = (plane[:,:,0]+8)//16
    upper = plane[:,:,1]+carry
    fixed = np.stack((_digit(plane[:,:,0]),_digit(upper),plane[:,:,2]+(upper+8)//16),axis=2)
    assert np.array_equal(fixed,_digits(_pack(y)))
    assert np.array_equal(plane.transpose(0,1,3,2) @ [1,16,256], _pack(y))
    out[6] = int((fixed!=plane).any(axis=(1,2,3)).sum())

    out[7] = _conditional_pairs(v,raw)
    out[8] = sum(_dependent(a,b) for a,b in zip(lo.reshape(len(y),16).T,mid.reshape(len(y),16).T))
    odd = d[:,:,:,[1,3]].reshape(len(y),12,2)
    b,c = odd.transpose(2,0,1)
    covariance = len(y)*(b*c).sum(0)-b.sum(0)*c.sum(0)
    out[9] = int(np.count_nonzero(covariance))

    nohigh = d.copy()
    nohigh[:,:,2] = 0
    light = _rows(_pack(_grid(nohigh,w.offset)))
    smaller = _sites(light)
    out[10] = int((smaller.sum(1)<sites.sum(1)).sum())
    zero = rows.copy()
    zero[:,:,6:] = 0
    out[11] = int((_charge(_sites(zero))<base).sum())

    _bound(12,base)
    assert np.all(base[(high!=0).any((1,2))]==256)
    _bound(13,np.where((high==0).all((1,2)),_charge(smaller),256))
    budget = abs(rows-light).sum(2)
    reserved = _sites(light,budget)
    assert np.all(reserved>=sites)
    _bound(14,_charge(reserved))

    alt = d.copy()
    alt[:,:,:,1] *= -1
    partner = _rows(_pack(_grid(alt,w.offset)))
    uncertain = np.maximum(abs(rows),abs(partner))
    _bound(15,256*(uncertain.sum(2).max(1)>_hi))

    col = sites.reshape(len(y),4,4)
    price = np.empty((len(y),4,4),dtype=np.int64)
    for j in range(4):
        p = rows.copy()
        p[:,:,6:] = np.tile(rows[:,4*j:4*j+4,6:],(1,4,1))
        price[:,:,j] = _sites(p).reshape(len(y),4,4).sum(2)
    worst = np.maximum.reduce([price[:,np.arange(4),perm].sum(1) for perm in permutations(range(4))])
    assert np.array_equal(price.diagonal(axis1=1,axis2=2),col.sum(2))
    _bound(16,_charge(worst[:,None]))

    varying = []
    for switches in product((0,1),repeat=3):
        choice = np.repeat([*switches,0],2)
        varying.append(_sites(np.where(choice,partner,rows)))
    _bound(17,_charge(np.maximum.reduce(varying)))

    distinct = np.zeros_like(sites)
    for i,a in enumerate(rows):
        grouped = {}
        for j,r in enumerate(a):
            key = min(tuple(r),tuple(-r))
            if key in grouped:
                k = grouped[key]
                if not np.array_equal(a[k],r):
                    distinct[i,k] = _outside(tuple(sorted(abs(r).tolist())),0,-_hi)
            else:
                grouped[key] = j
                distinct[i,j] = sites[i,j]
    assert np.array_equal(distinct.sum(1),sites.sum(1))
    _bound(18,_charge(distinct))

    norm = (d*d*[1,2,1,2]).sum(3).reshape(len(y),3,4).sum(1)
    norm += (_pack(w.offset)**2).sum(1)
    assert np.array_equal(norm,(packed**2).sum((1,3)))
    assert np.all((rows*rows).sum(2).reshape(len(y),4,4)<=norm[:,:,None])
    _bound(19,256*(8*norm.max(1)>=(_hi+1)**2))

    profile = {}
    for a,h in zip(lo,truth):
        profile.setdefault(a.tobytes(),set()).add(int(h))
    out[20] = sum(len(s)>1 for s in profile.values())

    frozen = _rows(_pack(_grid(_digits(raw),w.offset)))
    full = _charge(_sites(frozen))
    assert np.array_equal(full[ok],base)
    assert full.sum()>=base.sum()
    out[21] = int(full.sum())

    allocated = _allocate(col.sum(2))
    assert np.all(allocated>=base)
    out[22] = min(256*len(y),int(allocated.sum()))
    assert out[22] >= truth.sum()
    out[0] = int(truth.sum())
    return out


def _run():
    cases = [_screen(w) for w in _worlds().values()]

    def _line(i, name, data, kind, unit, limit):
        values = [c[i] for c in cases]
        if kind == 'refuted':
            assert sum(values)>0
        report = unit+' '+','.join(map(str,values))
        if kind == 'bound':
            report += f" total {sum(values)} vs {sum(c[0] for c in cases)}"
        _record(f"f{i:02}",name,data,kind,report,limit)

    _line(1,"L2 tap multiplicity orbits","whole signed raw tap classes","exact","states of 256","Generic columns leave all sign combinations")
    _line(2,"Affine L2 residue rank","tap halves mod two","exact","rank mod 8","Divisibility changes with input and support")
    _line(3,"Quadratic carry lift","binary cross terms of L2 taps","exact","low words","Many quadratic constraints remain")
    _line(4,"Range and stride lift","L2 pass interval and grid stride","exact","nonzero highs recovered","Stock range permits multiple lifts")
    _line(5,"Antipodal digit transport","half of raw outcomes and two carries","exact","corrections of 128","Recheck the asymmetric pass interval")
    _line(6,"Packing carry correction","odd pairs in three planes","exact","noncommuting histories","Packed raw alone loses carries")
    _line(7,"Condition on common taps","two odd sites of a raw source","exact","max shared bits","Dense pairs can share every sign")
    _line(8,"Independent middle digit","low and middle law after passage","refuted","dependent sites of 16","Same raw scalar supplies both planes")
    _line(9,"Product odd pair energy","two packed square means","refuted","biased pairs of 12","Cross term vanishes only in total energy")
    _line(10,"Drop the high contribution","unclipped sum of site prices","refuted","undercharges","Rare carries can increase the price")
    _line(11,"Discard earlier letters","clipped site sum with zero offset","refuted","undercharges","Offsets share the setup")
    _line(12,"Folded site histograms","unordered packed magnitudes per site","bound","bill","Overlapping failures pay repeatedly")
    _line(13,"Exceptional carry set","high digit indicator and remaining planes","bound","bill","Pays one on any nonzero high")
    _line(14,"Reserve carry margin","packed high displacement and lower digits","bound","bill","Local worst shifts omit cancellation")
    _line(15,"Unsigned packing envelope","absolute odd pair sums and other letters","bound","bill","One large site voids the certificate")
    _line(16,"Unknown offset assignment","multiset of setup columns","bound","bill","Requires every column pairing cost")
    _line(17,"Odd orientation elimination","unordered odd packed pairs by source","bound","bill","Independent site maxima lose orientation consistency")
    _line(18,"Coincident packed inequalities","folded signed row classes","bound","bill","Distinct large rows rarely coincide")
    _line(19,"Weighted source energy","raw digit squares with packing weights","bound","bill","Column energy overstates each site")
    _line(20,"Low sufficiency test","low words and enumerated deficits","refuted","ambiguous words","Passing prefixes with equal residues can differ")
    _line(21,"Total extension past L2","digit law on all L2 proposals","bound","bill","Pays for proposals with zero fresh mass")
    _line(22,"Optimal integer column budgets","separate physical column histograms","bound","bill","No slack transfer between columns")


if __name__ == "__main__":
    _run()
