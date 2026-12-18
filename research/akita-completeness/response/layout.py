from fractions import Fraction as F

Q = 2**32-99
ANCHORS = (862, 864, 959, 961)
RESPONSE = range(6, 10)


def window(b, i):
    r, start = divmod(16768+11*i, 256)
    visible = [j for j in range(start, min(start+11, 256)) if 32 <= 3*j-64*b < 63]
    assert r < 109 and len(visible) >= 8
    return r, visible


def decode_planes(b):
    indices = {}
    for index in range(1024*b,1024*(b+1)):
        plane = index//16
        if index%1024 >= 512:
            indices.setdefault(plane//3,set()).add(plane%3)
    return {j for j,d in indices.items() if {0,1} <= d}


def compression_indices(a):
    return {128*band+(8*u+k)//88 for band in range(8)
            for u in range(64*a+32,64*a+64) for k in range(8)}


def response_layout():
    for b,i in zip(RESPONSE, ANCHORS, strict=True):
        r, slots = window(b,i)
        data = decode_planes(b)
        assert set(slots) == data
        for j in slots:
            col = r*256+j
            assert (col-16768)//11 == i
            assert all((3*j+p)//64 == b for p in (0,1))
            assert all((3*j+p)%64 >= 32 for p in (0,1))
        for a in range(10):
            seen = compression_indices(a)
            assert i not in seen and max(k%128 for k in seen) < 59
            assert len(seen) in (24,32)
        print("block",b,"T0",i,"row",r,"visible",slots[0],slots[-1],"count",len(slots))
    assert 110*31*4 < Q//2
    assert min(11*59,1408) > 639
    assert 128*8 == 1024
    assert all((64*a+32)*2048 >= 65536 for a in range(10))


def list_size(d):
    return Q**128*16**d+2*Q**64*256**(d//2)


def entropy():
    d = 9*511
    assert list_size(d) < 2**22493
    assert Q**2048 > 2**65535
    for h in (8,10,11):
        cost = F(8**(256*(88-8*h)),Q**2048)
        assert cost < F(1,2**(65535-768*(88-8*h)))
        assert list_size(d)**2*cost < F(1,2**260)
    assert list_size(d)**2 * 8**(256*(88-8*7)) > Q**2048
    assert (2*Q**64*256**d)**2*8**(256*8) > Q**2048
    assert list_size(511)**2*8**(256*(88-8*3))*2**260 < Q**2048
    single = F(1,2**129)+F(1,2**130)
    assert 40*single < F(1,2**123)
    print("four blocks, 40 possible active rows, list under 2^22493, total exception below 2^-123")
    print("seven slots or charging the full paired dimension fails the worst-case list estimate")


def boundary():
    start = 12288+110*32
    assert start == 15808
    assert 29*1024-start == 108*128+64
    assert (start+110*128)-29*1024 == 12*16
    assert 4*2048 == 8*1024
    complete = [i for i in range(1024) if 108*256 <= 16768+11*i and 16768+11*i+11 <= 109*256]
    assert complete == list(range(990,1012)), complete
    assert max(110*512*8,28*2048*8,256*2048) <= 256*2048
    assert (6*list_size(9*511)*2**10000 < Q**1024)
    assert Q**2048 > 2**65000
    print("block 29, complete T0 rows",complete[0],complete[-1],"six late rows, list risk below 2^-10000")
    excluded = set(range(12,16)) | set(range(208,224))
    starts = (0,27,55,82,110)
    touched = {8*(i-starts[3])+p for i in (108,109) for p in range(8)}
    assert touched == set(range(208,224))
    for first in (0,2):
        kept = set(range(64*first,64*(first+2)))
        allowed = set(range(256))-kept-excluded
        assert len(allowed) == (112 if not first else 124)
        for a in (first,first+1):
            assert set(range(64*a,64*a+12)).isdisjoint(excluded|allowed)
    assert 3*256*32 == 12*2048
    bits = 2*128*32
    chain = 2*(255+127)
    d = 9*511+chain+2047+5*511+chain
    assert d == 10729
    count = 4*(2**bits)*(Q**128*16**d+2*Q**64*256**d)
    assert count*2**126 < Q**3007
    assert count*2**126 > Q**3006
    print("first four, 112 and 124 optional columns, dimension",d,"binary bits",bits)
    print("two conditional pairs, require at least 3007 of 3072 scalar dimensions, risk below 2^-126")


if __name__ == "__main__":
    response_layout()
    entropy()
    boundary()
