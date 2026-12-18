from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
from paths import Q,PAIRS


def group(case,i):
    if case=="repeat":
        return i//128%3
    assert case=="two"
    return int(i%128>=59)


def signature(case,r,j):
    if r<60:
        raw,slot = divmod(256*r+j,6)
        assert case=="repeat" or raw!=1408
        return ("response",slot)
    pos = r*256+j
    if pos<16768:
        if case=="two":
            return ("zero",)
        return ("opening",(pos-15360)%11,(pos-15360)//176%3)
    if pos<28032:
        i,l = divmod(pos-16768,11)
        return ("image",group(case,i),l)
    return ("tail",j)


def endpoints(case,a,j):
    if case=="two":
        return j%6,(j%11,j//128,j>=137)
    omitted = {0:64,1:61}.get(a)
    return j%6,(j%11,j//128,tuple((r*256+j)//176 for r in range(5) if r+60!=omitted))


def steps(case,active,a,u):
    graph = defaultdict(list)
    for j in range(16,256):
        if j//64 in active and not (j//64==a and (j%64<=13 or j%64>=53)):
            continue
        x,y = endpoints(case,a,j)
        graph[x].append((y,j))
        graph[y].append((x,j))
    start,end = endpoints(case,a,u)
    queue,seen = [(start,(u,))],{start}
    for v,route in queue:
        if v==end:
            return route
        for w,j in graph[v]:
            if w not in seen:
                seen.add(w)
                queue.append((w,route+(j,)))
    raise ValueError((case,a,u))


def routes(case):
    out = []
    for pair in PAIRS:
        for index,a in enumerate(pair):
            residual = {109}
            if case=="repeat" and a<2:
                residual.add((64,61)[a])
            for u in range(64*a+27,64*a+47):
                route = steps(case,pair[index:],a,u)
                assert len(route)%2==0 and min(route)>=16
                for r in range(110):
                    if r in residual:
                        continue
                    counts = defaultdict(int)
                    for n,j in enumerate(route):
                        counts[signature(case,r,j)] += (-1)**n
                    assert not any(counts.values()),(case,r,route)
                out.append([len(residual),*sorted(residual),len(route),*route])
    assert len(out)==80
    Path(case+".paths").write_text("".join(" ".join(map(str,x))+"\n" for x in out))
    print(case,"paths",len(out),"max residual rows",max(x[0] for x in out))


def middle(case):
    if case=="two":
        windows = ((1,(68,69,70,74,75,76)),)
        period = 11
    else:
        windows = ((1,range(71,77)),(2,range(93,99)),(2,(*range(77,82),*range(93,99))))
        period = 33
    for kind,rows in windows:
        assert len(set(r%11 for r in rows))==len(rows)
        for r in rows:
            for j in range(88,99):
                assert signature(case,r,j)[0:2]==("image",kind)
    for r in range(66,109-period):
        for j in range(256):
            assert signature(case,r,j)==signature(case,r+period,j)
    if case=="repeat":
        irregular = {r for r in range(66,109)
                     if any(signature(case,r,j)!=signature(case,r,j-11) for j in range(11,256))}
        assert irregular=={76,87,98}
        known = set(range(93,99))
        for r in range(66,82):
            assert (r+27-66)%33+66 in known
            known.add(r)
        assert known==set(range(66,82))|set(range(93,99))
        for j in range(16,256):
            assert j+1056<1408 and (j+1056)%11==j%11
            for k in range(8):
                assert group(case,(8*j+k)//11)==group(case,(8*(j+1056)+k)//11)
    else:
        for band in range(8):
            assert all(group(case,128*band+i)==group(case,i) for i in range(128))
    print(case,"minor sizes",*(len(rows) for _,rows in windows),"period in rows",period)


def mass():
    first = F(4*11*8**(10*256),Q**256)
    assert first<F(1,2**506)
    def bad(rank,seed,raw,extra=0):
        return F(2*Q**512 * 256**(rank*1024+seed*8192+extra),Q**(raw*2048-extra))
    assert bad(22,1,6,511)<F(1,2**39000)
    assert bad(24,0,6)+bad(24,6,11)<F(1,2**39000)
    single = 1024+255+2047+5*511+511
    both = single+1024
    assert single<=6905 and both<=8953
    assert first+F(1,2**39000)+F(1,2**522)<F(1,2**505)
    print("two final dimensions",single,both,"joint local loss below 2^-505 in each case")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    for name in ("two","repeat"):
        middle(name)
        routes(name)
    mass()
