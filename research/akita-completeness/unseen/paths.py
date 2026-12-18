from collections import deque
from fractions import Fraction as F
from math import gcd

Q = 2**32-99
PAIRS = ((0, 2), (3, 1))


def path(period, address, excluded):
    def endpoints(j):
        return j%30, 30+j%(11*period)
    graph = [[] for _ in range(30+11*period)]
    for j in range(16, 256):
        if j//64 not in excluded:
            x, y = endpoints(j)
            graph[x].append((y,j))
            graph[y].append((x,j))
    start, finish = endpoints(address)
    todo, seen = deque([(start,())]), {start}
    while todo:
        at, steps = todo.popleft()
        if at == finish:
            return steps
        for k, j in graph[at]:
            if k not in seen:
                seen.add(k)
                todo.append((k,steps+(j,)))
    return None


def check_paths(p):
    longest = 0
    for pair in PAIRS:
        for index,a in enumerate(pair):
            frozen = pair[index:]
            for off in range(27,47):
                u = 64*a+off
                steps = path(p,u,frozen)
                assert steps and len(steps)%2 == 1
                assert all(16<=j<256 and j//64 not in frozen for j in steps)
                longest = max(longest,len(steps))
                changes = (u,)+steps
                for modulus in (30,11*p,5,11):
                    totals = [0]*modulus
                    for h,j in enumerate(changes):
                        totals[j%modulus] += (-1)**h
                    assert not any(totals)
    print("period, paths, longest repair",p,80,longest)


def check_indices(p):
    assert gcd(256,11*p)==p and 8%p==0
    start = 16768
    assert start+11*1024==109*256+128
    assert start==65*256+128
    assert 11*p//gcd(8,11*p)==11
    assert len({r*256%30 for r in range(60)})==15
    assert 110*8-12==29*64-15808//16
    first_bit = 12+512*8//2048+8+5
    assert first_bit==27 and first_bit+5*256*32//2048==47
    for j in range(88,176):
        late = j+616
        assert 640<=late<1408 and (late-j)%(11*p)==0
        for t in (j,late):
            repair = 1408+(t-1408)%5
            assert repair>=1408 and repair%5==t%5
        for band in (55,82):
            r,g = divmod(8*j,64)
            assert 66<=band+r<=103 and g%8==0
    assert gcd(27,11)==1
    assert sorted(27*i%11 for i in range(11))==list(range(11))
    for r in range(66,98):
        assert (256*(r+11)-256*r)%(11*p)==0
    for i in (862,864,959,961):
        assert i%128>=59
    for i in range(59):
        replacement = 59+(i-59)%p
        assert 59<=replacement<128 and (replacement-i)%p==0


def check_mass():
    for p in (1,2,4,8):
        check_indices(p)
        check_paths(p)
        r = (p+1)//2
        loss = F(2*2**11*8**(5*p*2048),Q**(2048*r))
        assert loss < F(1,2**4083)
    assert path(8,64+30,(1,3)) is None
    assert path(8,2*64+31,(2,3)) is None
    rank = 2048*(15+5+1+11+1)
    seed = 8*2048
    listed = 2*Q**512 * 256**((rank+seed)//2)
    middle = F(listed,Q**(2*6*1024))
    assert middle < F(1,2**39000)
    ordinary = 255 + 2047 + 5*511
    both = 2*2048 + ordinary
    single = 2*1024 + ordinary
    def cost(r):
        return F(4*(Q**128*2**both+2*Q**64*4**single),Q**r)
    assert cost(512)<F(1,2**522) and cost(511)>F(1,2**522)
    assert F(1,2**4083)+middle+cost(512)<F(1,2**521)
    assert 4*Q**64*4**both>Q**512
    print("middle dimensions, one and both",rank//2,rank,"seed",seed)
    print("last dimensions, one and both",single,both)
    print("rank losses below powers of two",-4083,-39000,-522,"combined",-521)
    print("negative controls: reversed order, adjacent pairing, rank 511, full cost on one sign")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check_mass()
