from collections import Counter
from fractions import Fraction as F
from math import ceil, comb, factorial, isqrt
from itertools import combinations_with_replacement
import json
from slots import BASE, front
from pricesliced import projected, prices, grid


def alternate():
    law=[1]
    for factor in [10]*3+[9]*20:
        out=[0]*(len(law)+64*factor)
        for square,n in Counter(x*x for x in range(-8,8)).items():
            for i,w in enumerate(law):
                out[i+factor*square]+=n*w
        law=out
    assert sum(law)==2**92 and 16*(len(law)-1)==14336*15
    assert sum(16*i*w for i,w in enumerate(law))==15*224*43*2**91
    rates=grid.tariff(0)
    bills=Counter()
    for i,count in enumerate(law):
        k,r=divmod(16*i,15)
        next_rate=rates[min(k+1,len(rates)-1)]
        bills[((15-r)*rates[k]+r*next_rate+14)//15]+=count
    mean=ceil(F(sum(k*w for k,w in bills.items()),2**92))
    assert mean==394888703
    powers=[ceil(abs(F(sum((k-mean)**i*w for k,w in bills.items()),2**92))) for i in range(7)]
    row=[0]*7
    for terms in combinations_with_replacement(range(7),8):
        d=sum(terms)
        if d>6:
            continue
        count=factorial(d)*factorial(8)
        for size in Counter(terms).values():
            count//=factorial(size)
        for degree in terms:
            count//=factorial(degree)
            count*=powers[degree]
        row[d]+=count
    fourth=F(sum(k**4*w for k,w in bills.items()),2**92)
    assert (mean,tuple(row),fourth)==projected(3,20)
    print("Direct 23-word convolution matched the mean, seven row moments and tariff fourth moment.")


def rounded():
    total=0
    for middle in range(512):
        j=(3*middle+1)%512
        high=(middle-171)%512
        two=middle<144 and (middle%48)<32
        assert two==(len(front(middle))==4)
        mu,m2,m4=(405,531000,946*10**9) if two else (290,429000,597*10**9)
        cells=28-int(high<448)
        spectral=111200+(cells-16)*9735
        inputs=224*(8*83+(7-(high>=448))*47)
        for p in (high,high+512):
            if p<840:
                inputs+=224 if 432<=p<752 or 768<=p<832 else 14336
        z=ceil(F(171*(spectral+8*inputs),10**6))
        d=ceil(F(1465*(16128+28*175),10**6))
        second=(isqrt(m2-1)+1+z+d)**2
        fourth=(isqrt(isqrt(m4-1))+1+2*z+d)**4
        f=296808632440+6*314704*second+4*8241600*(mu+d)+fourth+30000
        opening=j<240 and not (96<=j<120)
        if opening:
            n=157353
            f+=ceil(F((isqrt(isqrt(f-1))+1)**3,250))+6*n*(314705+second)+8*n*397*(mu+d+1)+3*n*n
        cost=(2270 if j<32 else 1935 if j<80 else 3542 if 96<=j<120 else
              867 if j<240 else 896 if j<272 else 859)*10**6
        total+=F(cost*f,(2000 if opening else 1900)**4)
    variable=F(200,199)*F(7,2500)*F(1069,1000)*total/(509440000000-F(18,25)*513804708048)
    ppm=346+ceil(variable*10**6)
    assert 9881<ppm<10000
    print("Coarse L3 ceiling in ppm",ppm)


def controls():
    mask=0x202a482d440d1818100a013012020c10
    positions=[i for i in range(128) if mask>>i&1]
    assert len(positions)==31 and sum(comb(p,k) for k,p in enumerate(positions,1))<2**98
    def distance(word):
        weights=[]
        for f in range(1,256):
            product=0
            for j in range(8):
                if f>>j&1:
                    product^=((word<<j)|(word>>(128-j)))&((1<<128)-1)
            weights.append(product.bit_count())
        return min(weights)
    assert distance(mask)==31 and distance(mask^mask)==0
    assert sum(comb(128*17,i) for i in range(397)) * 180 * 255 * 2**47 < 2**(91*17)
    print("Two equal supports can cancel. The individual distance test cannot price a merged mask.")
    papers=json.loads((BASE/"freerows/graph.json").read_text())
    assert len({p["id"] for p in papers})==len(papers)==7
    assert len({p["snapshot"] for p in papers})==1
    for p in papers:
        assert p["source_url"]=="https://eprint.iacr.org/"+p["id"]
        assert p["route"]=="matched_claim" and len(bytes.fromhex(p["pdf_sha256"]))==32
        assert p["snapshot"]+"#page=" in p["page_url"]
    print("Seven Graphify records on one snapshot.")


if __name__=="__main__":
    prices["setup"]()
    alternate()
    rounded()
    controls()
