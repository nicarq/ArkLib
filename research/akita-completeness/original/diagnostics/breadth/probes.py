from fractions import Fraction as _Q

_budget = _Q(25792, 10000*2**136)


def _floor(k, p):
    u = _Q(k-40,40*(k-1)) if k>40 else _Q(0)
    assert 0 <= u < _Q(1,40) <= p <= 1
    return (1-40*u)*((1-p)/(1-u))**k


def _run():
    print('probes', 'admission', 'lower_dyadic_exponent', 'above_budget', sep='\t')
    for k in (40,128,512,4096):
        for p in (_Q(1,40),_Q(3,100),_Q(1,20),_Q(1,10),_Q(1,2)):
            v = _floor(k,p)
            n = v.denominator.bit_length() - v.numerator.bit_length()
            n += v*2**n < 1
            assert 1 <= v*2**n < 2
            print(k,p,n,int(v>_budget),sep='\t')
    v = _floor(4096,_Q(1,40))
    assert _Q(350,100000) < v < _Q(351,100000)
    assert _budget/v < _Q(1,2**126)
    u = _Q((4096-40)*2**22//(40*4095),2**22)
    assert u == _Q(51929,2097152) and (u*2**(12*129)).denominator == 1
    for p,bits in ((_Q(1,40),126),(_Q(3,100),96)):
        lower = (1-40*u)*((1-p)/(1-u))**4096
        assert _budget*2**bits < lower <= _floor(4096,p)
        if bits==126:
            assert _Q(35,10000) < lower
    assert _Q(39,40)**4096 < _Q(1,2**149)


if __name__ == '__main__':
    _run()
