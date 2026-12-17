"""S2 response, partial and T1 windows. Indices count R128 entries."""
from fractions import Fraction as F
from bounds import Q,D,bits,geometry,transfer
from aligned import local_indices
import json

def maps():
    geometry()
    z={}
    e={}
    inner={}
    occupied=0
    for b in range(30):
        x=1024*b
        if x<12288:
            pos=sorted({i//48 for i in range(x,x+1024)})
            if set(pos).intersection(range(128,195)):
                continue
            all_reads=set()
            for j in pos:
                for k in range(110):
                    loc=256*k+j
                    assert loc*2048<57546368 or k==109
                    assert loc<16768+1024*11 or loc*2048>=57546368
                    if 16768<=loc<16768+1024*11:
                        all_reads.add((loc-16768)//11)
            frozen={i for i in all_reads if i<640}
            choices=[]
            for r in range(10):
                candidates=[j for j in pos if 48*j>=x and 48*(j+1)<=x+1024 and
                          all(64*r+3*j-x//16+h not in frozen for h in range(3))]
                assert len(candidates)>=14
                chosen=candidates[0]
                digit=8*(256*66+chosen-16768)
                assert digit>=0 and digit+8<=640*88
                assert all(((j*256+chosen-16768)*8)//11 not in {digit//11,(digit+7)//11}
                           for j in range(110) if j!=66)
                choices.append(chosen)
            z[b]=dict(columns=[min(pos),max(pos)+1],all_reads=len(all_reads),
                      aligned_read_count=len(frozen),witness_positions=choices)
        elif 12288<=x and x+1024<=15808:
            rows=sorted({(i-12288)//32 for i in range(x,x+1024)})
            assert rows==list(range(32*(b-12),32*(b-11)))
            e[b]=[rows[0],rows[-1]+1]
        elif 15808<=x and x+1024<=15808+110*128:
            rows=list(local_indices(b))
            assert set(rows)=={(i-15808)//128 for i in range(x,x+1024)}
            inner[b]=[rows[0],rows[-1]+1]
        occupied+=1
    assert occupied==26
    assert 4*128*8==32*128 and 110*32+12288==15808
    assert set(z)==set(range(6))|{10,11} and set(e)=={12,13,14} and set(inner)==set(range(16,29))
    return z,e,inner


def report():
    z,e,t=maps()
    common=[b for b in e if e[b][1]<=65]+[b for b in t if t[b][1]<=65]
    expanded=sorted(set(z)|set(e)|set(t))
    aligned=sorted(set(z)|{12,13}|set(t))
    assert 128**4<Q//2 and 57546368<=D*(256*109+195)
    assert len(expanded)==24
    assert len(common)==9 and len(aligned)==23
    p=F(1009,1000)*(109*F(1,2**218)+8*F(1,2**247)+F(8,2**336)
       +109*F(1,2**5000)+24*F(1,2**223)+13*F(1,2**19450)
       +F(1,2**5600)+80*F(1,2**5631))
    assert bits(p)>=211
    return dict(response=z,partials=e,images=t,uniform_joint_bits=bits(p),
                ideal_joint_bits=transfer(bits(p)),classes={
                 key:dict(covered=items,remaining=sorted(set(range(30))-set(items)),
                          energy=449000*(len(items)-int(key=='aligned')))
                 for key,items in [('arbitrary',common),('aligned',aligned),('tail_span',expanded)]})

if __name__=='__main__':
    if not __debug__: raise RuntimeError('assertions required')
    print(json.dumps(report(),indent=2))
