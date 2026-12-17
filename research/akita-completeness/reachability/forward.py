"""Paper-level sparse construction, for the pinned 30-variable fp32 dense schedule."""
import hashlib
import json
from fractions import Fraction as F
from math import ceil, comb, isqrt
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'witness'))
from history import levels, digits, D, W, Q, ALPHA, DELTA, GAIN, gram, dot, require
from prefix import ZERO, pack, mul, digest


def product(a,b):
    return tuple(x%Q for x in mul(a,b))


def solved_inverse(v):
    def conv(a,b):
        n=len(a)
        t=[0]*n
        for i,x in enumerate(a):
            if not x:
                continue
            for j,y in enumerate(b):
                if i+j>=n:
                    t[i+j-n]-=x*y
                else:
                    t[i+j]+=x*y
        return tuple(x%Q for x in t)
    def rec(v):
        if len(v)==1:
            return (pow(v[0],-1,Q),)
        m=tuple(-a if j%2 else a for j,a in enumerate(v))
        norm=conv(v,m)
        require(not any(norm[1::2]),'parity of norm')
        w=rec(norm[::2])
        return conv(m,tuple(x for t in w for x in (t,0)))
    out=rec(v)
    require(product(v,out)==(1,)+(0,)*(D-1),'nonunit')
    return out


def center(x):
    return (x+Q//2)%Q-Q//2


def planes(v,b,n):
    return list(zip(*(digits(center(x),n,b) for x in v),strict=True))


def geometry():
    a=json.loads((HERE.parent/'witness/input/fp32_dense.aks').read_text())
    s,=[r['schedule'] for r in a['rows'] if r['schedule']['root']['input_witness_len']==2**30]
    expected=[
        (2048,256,512,1024,5,6,1,11,8,268288,23068672,256,1,11264),
        (2048,256,256,110,1,3,1,8,4,15808,1802240,512,1,1792),
        (128,128,1024,30,1,3,10,8,1,3312,307200,128,2,2400),
        (128,128,512,12,1,2,8,7,1,1108,86016,128,2,672)]
    for h,l in enumerate([s['root'],*s['recursive_folds'][:3]]):
        p=l['params']
        g,=p['groups']['entries']
        profile=g['profile']
        o=g['opening']
        da,db,m,b,inner,depth,rank,dig,slices,offset,count,width,rb,cb=expected[h]
        A=profile['inner']['matrix']
        B=profile['outer']['matrix']
        info=A['security_route']['Linf']
        require(info['ring_dimension']==da and info['modulus_profile']=='Q32Offset99','field')
        require(A['input_width']==m*inner and A['output_rank']==rank,'A')
        require((B['output_rank'],B['input_width'],B['sis_table_key']['ring_dimension'])==(rb,cb,db),'B')
        require(profile['outer_slice_count']==slices and p['witness_chunk']['num_chunks']==1,'slices')
        require(p['payload_mode']=='Compressed','compression')
        require(profile['blocks']['positions_per_block']==m and profile['blocks']['live_blocks']==b,'blocks')
        require(profile['inner']['digits']==dict(log_basis=[7,3,4,4][h],num_digits=inner),'source')
        require(profile['outer']['digits']==dict(log_basis=[3,4,4,5][h],num_digits=dig),'T')
        require((o['num_digits_fold'],o['log_basis_open'],o['num_digits_open'])==(depth,[3,4,4,5][h],dig),'Z and E')
        require(o['fold_challenge_config']=={'count_pm1':31,'count_pm2':10 if not h else 0},'family')
        if h<2:
            require(o['opening_method']['SubringCoefficientPacking']['challenge_subring_dimension']*4==width,'packing')
            require(p['ring_relation_mode']=='QuotientLift','quotients')
        else:
            require(o['opening_method']=='EvaluationTrace' and p['source_encoding']=={'TensorSubfieldProjection':{'extension_degree':4}},'ET')
            require('ReducedEvaluation' in p['ring_relation_mode'],'reduced evaluation')
        require(offset*128==m*inner*depth*da+b*width*dig and count==rank*b*dig*da,'offset')
        if h==3:
            require(l['output_witness_len']-offset*128-count==24576,'suffix')
    require(2**32-99==Q and all(Q%i for i in range(2,isqrt(Q)+1)), 'prime')


def mono(x):
    return (x%Q,)+(0,)*(D-1)


def reassemble(blocks):
    return [v for a in blocks for v in a]


def challenge(h):
    return tuple([1]*31+([2]*10+[0]*23 if h==0 else [0]*97))


def check_challenge(c,h):
    a,b=[i for i,x in enumerate(c) if abs(x)==1],[i for i,x in enumerate(c) if abs(x)==2]
    require(len(c)==(64 if h==0 else 128) and len(a)==31 and len(b)==(10 if h==0 else 0),'weight')
    require(all(x in (0,1,-1,2,-2) for x in c),'entry')
    require(a==list(range(31)) and b==list(range(31,31+len(b))), 'rank 0')
    bits=(comb(len(c),31)*comb(len(c)-31,len(b))).bit_length()-1+len(a)+len(b)
    require(bits>=128,'rank interval')


def make(plan, export=False):
    geometry()
    S={}
    def put(j,v):
        require(0<=j<40960 and j not in S and len(v)==D,'duplicate setup slot')
        S[j]=v
    def read(j):
        return S.get(j,ZERO)
    def clear(j,n):
        require(all(read(k)==ZERO for k in range(j,j+n)),f'unexpected nonzero element {j}..{j+n-1}')
    def impulse(j,k,x):
        require([read(t) for t in range(j,j+16)]==[mono(x) if i==k else ZERO for i in range(16)],'impulse')

    root=plan['root_column']
    s1=plan['s1']
    n,(g,a)=s1[3][:2]
    put(16*root+2*g,mono(8**a))
    for r in s1[2:]:
        x,e=r[4:6]
        put(16*x+2*(e//16)+e%2,mono(16**((e%16)//2)))
    for i,((block,j),row) in enumerate(zip(plan['s2'],plan['t2rows'],strict=True)):
        scale=2 if i<2 else 1
        put(row*1024+j,mono(pow(scale,-1,Q)))

    requested={}
    for r in s1[:3]:
        for col in r[:2]:
            pos,k=divmod(col,5)
            require(pos!=0 and pos not in requested and k<4,'root placement')
            requested[pos]=4*128**k
            require(digits(requested[pos],5,128)==[4*int(i==k) for i in range(5)],'root carry')
    require(root%5==0 and root//5 not in requested and n>1 and n+768<1024,'root disjoint')
    c0,c1,c2,c3=[challenge(h) for h in range(4)]
    for h,c in enumerate([c0,c1,c2,c3]):
        check_challenge(c,h)
        check_challenge(tuple(-x for x in c),h)
    def difference(c):
        other=(-1,)+c[1:]
        check_challenge(tuple(-x for x in other),0 if len(c)==64 else 1)
        return [x-y for x,y in zip(c,other)]
    require(difference(c0)==[2]+[0]*63 and difference(c1)==[2]+[0]*127,'constant difference')
    inp1={}
    for x,value in requested.items():
        u=next(i for i,y in enumerate(digits(value,5,128)) if y)
        k=5*x+u
        require(digits(8,6,8)==[0,1,0,0,0,0], 'Z0')
        slot=divmod(6*k+1,256)
        require(slot not in inp1,'Z0 collision')
        inp1[slot]=1
    for i in (n,n+768):
        j=268288+i*176+g*22+2*a
        require(j%16==0 and digits(8**a,11,8)[a]==1,'T0')
        slot=divmod(j//16,256)
        require(slot not in inp1,'T0 collision')
        inp1[slot]=1
    require(sorted(inp1)==sorted((i,r[4]) for r in s1 for i in r[2:4]),'L1 input')
    require(len({i for i,j in inp1})==8 and all(j for i,j in inp1),'L1 position 0')
    inp2={}
    for i,r in enumerate(s1):
        x,e=r[4:6]
        if i<2:
            require(digits(2,3,16)==[2,0,0],'Z1')
            inp2[divmod(3*x*16,1024)]=mono(2)
        else:
            d=(e%16)//2
            require(digits(16**d,8,16)[d]==1,'T1')
            for idx in r[2:4]:
                inp2[divmod(15808+idx*128+e,1024)]=mono(1)
    require(sorted(inp2)==[tuple(x) for x in plan['s2']] and all(j for i,j in inp2),'L2 input')
    inp3={}
    for (b,j),r in zip(sorted(inp2),plan['t2rows'],strict=True):
        w=inp2[b,j]
        require(pack(w)==w,'packed impulse')
        z=mul(w,c2)
        lo,mi,hi=planes(z,16,3)
        require(mi==hi==ZERO,'Z2 carry')
        inp3[divmod(j*3,512)]=pack(lo)
        inp3[divmod(3312+80*b+8*r,512)]=mono(1)
    require(len(inp3)==12 and sorted(b for b,j in inp3)==list(range(12)) and len({j for b,j in inp3})==12,'L3 assignment')
    require(all(0<j<512 for b,j in inp3),'L3 evaluation')
    z3=[ZERO]*512
    targets={}
    for (i,j),poly in sorted(inp3.items()):
        inv=solved_inverse(poly)
        z3[j]=mul(poly,c3)
        for r in range(8):
            data=hashlib.shake_256(f"inner image {i} {r}".encode()).digest(D*6)
            values=tuple(sum((15 if data[k*D+x]%2 else -16)*32**k for k in range(6))%Q for x in range(D))
            planes7=planes(values,32,7)
            require(planes7[-1]==ZERO and set(reassemble(planes7[:-1]))=={-16,15},'T3 decomposition')
            targets[i,r]=values
            put(512*r+j,product(inv,values))

    for col in [5*x+k for x,y in requested.items() for k,d in enumerate(digits(y,5,128)) if d]:
        clear(16*col,16)
    impulse(16*root,2*g,8**a)
    for i in [n,n+768]:
        clear(176*(i%128)+22*g+2*a,2)
    for ix,r in enumerate(s1):
        j,e=r[4:6]
        if ix<2:
            clear(16*j,16)
        else:
            impulse(16*j,2*(e//16)+e%2,16**((e%16)//2))
            for b in r[2:4]:
                lo=max(110*h//4 for h in range(4) if 110*h//4<=b)
                clear(128*(b-lo)+2*(e//2),2)
    for (b,j),r in zip(sorted(inp2),plan['t2rows'],strict=True):
        for row in range(10):
            require(product(read(1024*row+j),inp2[b,j])==mono(int(row==r)),'A2')
        for row in range(2):
            clear(2400*row+80*b+8*r,1)
    for (b,j),v in inp3.items():
        for row in range(8):
            require(product(read(512*row+j),v)==targets[b,row],'A3')
    known=[pack(v) for z in z3 for v in planes(z,32,2)]+[ZERO]*84
    known += [pack(v) for i in range(12) for r in range(8) for v in planes(targets[i,r],32,7)]
    require(len(known)==1780,'length')
    if export:
        tape=dict(root=[[b,x,y] for b in (0,1) for x,y in requested.items()]+[[b,root//5,1] for b in (n,n+768)],
                  setup={128*j+k:x for j,v in S.items() for k,x in enumerate(v) if x},
                  signs=[{"1":"flip_except_first", str(n+768):"negate"},
                         {str(r[3]):("flip_except_first" if i<2 else "negate") for i,r in enumerate(s1)}, {}, {}])
        print(json.dumps(tape,separators=(',',':'),sort_keys=True))
    return known,dict(root_blocks_0_and_1=requested,other_root_blocks=[n,n+768],other_position=root//5,
                      setup_sha256=hashlib.sha256(json.dumps(sorted(S.items())).encode()).hexdigest(),
                      setup_nonzero_coordinates=sum(bool(x) for v in S.values() for x in v),
                      packed_sha256=digest(known),max_z3=max(abs(x) for v in z3 for x in v),
                      packed_source_energy=sum(dot(v,v) for v in known))


def evaluate(known):
    l4=levels()[0]
    keep=244
    blocks=[known[256*i:256*i+keep] for i in range(7)]
    require(all(len(a)==keep for a in blocks),'projection')
    energies=[sum(dot(v,v) for v in a) for a in blocks]
    total=sum(energies)
    off,cross=gram(blocks,D)
    var=2*F(W*(W-1),D*(D-1))*off/ALPHA + 4*(GAIN/D)**2*cross
    lam=max(energies)+isqrt(off+2*cross)+1
    aux=180*D*2
    v=var+4*(GAIN/D)**2*lam*D*aux
    low=(31-138*DELTA)*total
    gap=low-l4.cap
    require(gap>0,'mean')
    upper=v/(v+gap**2)
    return dict(energy=energies,off=off,cross=cross,op_sq_upper=lam,aux_energy_upper=aux,
                variance_upper=ceil(v),mean_lower=str(low),gap=str(gap),pass_upper=str(upper),
                pass_upper_ppm=ceil(10**6*upper))


if __name__=='__main__':
    plan=json.loads((HERE/'plan.json').read_text())
    if '--export' in sys.argv:
        make(plan,True)
        sys.exit()
    data,info=make(plan)
    info['result']=evaluate(data)
    print(json.dumps(info,indent=2))
