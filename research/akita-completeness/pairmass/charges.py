from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from math import ceil, gcd, isqrt
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"exteriorlaw"))
from exterior import R, K, c, verify, ceildiv, price
from prefix import options

N = 512
GROUP = 16
STEP = N//GROUP
UNIT = 10**9
Q = 2**32-99
FAMILIES = ("separate","two","repeat","constant","alternating","field")


def read(path,cols):
    data = [tuple(map(int,line.split())) for line in Path(path).read_text().splitlines()]
    assert all(len(row)==cols for row in data)
    return data


def root(x):
    assert x>=0
    return isqrt(x-1)+1 if x else 0


def direction(data,b,i):
    def difference(t,h):
        pos = b*131072+t%128
        sign = 1 if 0<=t<128 else -1
        return sign*(data[pos+128*h]-data[pos])
    entries = []
    for n in range(1,65):
        h = 137*n%1024
        entries.append(difference(i,h))
        for k in (16,32,48):
            entries.append(difference(i-k,h)+difference(i+k,h))
    divisor = gcd(*entries)
    if not divisor:
        return ()
    if next(x for x in entries if x)<0:
        divisor = -divisor
    return bytes(64+x//divisor for x in entries)


def opening(name):
    data = memoryview(Path(name+".source").read_bytes()).cast("b")
    assert len(data)==30*1024*128 and min(data)>=-16 and max(data)<=16
    masks = [line.split()[0] for line in Path(name+".basis").read_text().splitlines()]
    assert len(masks)==30 and all(len(mask)==128 and set(mask)<=set("PCR") for mask in masks)
    lines = [direction(data,b,i) for b,mask in enumerate(masks)
             for i,key in enumerate(mask) if key=="P"]
    assert 2*64**2<Q
    histogram = Counter(lines)
    active = len(lines)
    peak = 30 if () in histogram else min(30,max(histogram.values(),default=0))
    return active,len(histogram),peak


def phase_check():
    assert 2**32==Q+99
    assert 99*F(85,2)**2/Q + F(9*1200**2,Q**4)<F(1,20000)
    assert (99*F(85,2)/Q)**2 + F(9*1200**2,Q**4)<F(1,10**10)
    assert F(1513,4)+F(8,20000)<379
    assert 379*416+F(240*224**2,10**10)<157665
    assert 42*27*448**2 < 2**30
    assert 30*4096000 <= (30000-6000)**2


def certificates(name):
    raw,frequency = read(name+".bounds",8),read(name+".harm",9)
    assert [v[0] for v in raw]==[v[0] for v in frequency]==list(range(N))
    diag = (max(x[3] for x in raw),
            max(ceildiv(683*(832*UNIT+2*x[1]),2*UNIT) for x in frequency),
            max(x[4] for x in frequency),
            max(ceildiv(9*x[2],126976**2) for x in raw))
    spectra = min(x[7] for x in frequency),max(x[5] for x in frequency)
    rows = read(name+".pair",5)
    expected = [(g+STEP*i,g+STEP*j) for g in range(STEP)
                for i in range(GROUP) for j in range(i)]
    assert [x[:2] for x in rows]==expected
    assert min(min(x[2:]) for x in rows)>=0
    pair = tuple(max(row[i] for row in rows) for i in (2,3,4))
    line = opening(name)
    print(name,"diagonal",*diag,"spectral",*spectra,"cross",*pair,"openings",*line)
    print("lag digest",sha256(Path(name+".pair").read_bytes()).hexdigest())
    assert all(x<=y for x,y in zip(diag,(350000,285000,32000,1600),strict=True))
    assert spectra[0]>=900000000 and spectra[1]<=36000000
    assert max(pair)<=200
    return line[2]


def slope(ch):
    m,e = max(ch,key=lambda z:price(*z))
    i = (6*e-m*R+50*(6-m))//(50*(6-m))
    if i<0:
        return 0
    b = c.cover()
    i = min(i,len(b)-2)
    return 6*(b[i+1]-b[i])


def signed_bound(peak):
    first = F(350000+285000+2*15*200,16)+2
    second = F(32000+15*200,16)
    third = F(peak*157665,512)+1
    assert first<=201**2 and second<=47**2
    assert (201+47+40)**2+third<304**2
    assert F(304**2*98**2,10**12)<F(9,10000)
    return (201+47+40)**2+third


def rms(a):
    return F(N*sum(x*x for x in a),K**2*50**2)


def application(name,cells,rows,peak):
    coefficients = [slope(options(j,u,cells)) for j,u,v,w in rows]
    energy = rms(coefficients)
    assert energy<=F(98**2,10**12)
    upper = signed_bound(peak)*energy
    print(name,"slope RMS ppb, signed variance ppm, remaining norm ppm",
          root(ceil(10**18*energy)),ceil(10**6*upper),30000-root(ceil(10**12*upper)))
    assert upper<F(9,10000)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    verify()
    phase_check()
    data = json.loads(Path("inputs.json").read_text())
    assert tuple(data)==FAMILIES
    for name,(cells,rows) in data.items():
        peak = certificates(name)
        application(name,cells,rows,peak)
