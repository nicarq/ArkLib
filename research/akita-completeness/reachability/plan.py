"""Find compatible native addresses in the pinned 30-variable schedule."""
import random
import json

def pair_candidates():
    out = []
    for k in range(1,2560):
        if k%5==4:
            continue
        i,j = divmod(6*k+1,256)
        for z in range(k+128,2560,128):
            if z%5==4:
                continue
            v=(6*z+1)//256
            if i!=v and j!=0:
                out.append((k,z,i,v,j))
    return out


def choices():
    out=[[],[],[],[]]
    for k,z,i,v,j in pair_candidates():
        t,l = divmod(48*j,1024)
        if t in [1,7]:
            out[t==7].append((k,z,i,v,j,0,[(t,l)]))
        if i>7:
            continue
        for e in range(128):
            u,w=[divmod(15808+128*b+e,1024) for b in [i,v]]
            if u[0]==15 and 18<=w[0]<=21:
                out[2].append((k,z,i,v,j,e,[u,w]))
    for n in range(256):
        for g in range(8):
            for a in range(10):
                pos=268288+176*n+22*g+2*a
                i,j=divmod(pos//16,256)
                if j==0 or pos%16:
                    continue
                for e in range(128):
                    u,w=[divmod(15808+128*b+e,1024) for b in [i,i+33]]
                    if 23<=u[0]<=28 and w[0]==29:
                        out[3].append((n,(g,a),i,i+33,j,e,[u,w]))
    return out


def addresses(pattern,rng):
    pulse=[u for p in pattern for u in p[-1]]
    if len(set(x for p in pattern for x in p[2:4]))<8:
        return
    cols=[p[4] for p in pattern]
    if len(set(cols))!=4:
        return
    t=[t for t,j in pulse]
    js=[j for t,j in pulse]
    if len(set(j*3//512 for j in js))!=6 or min(js)==0:
        return
    data0=[p[x] for p in pattern[:3] for x in (0,1)]
    if any(k%5==4 for k in data0) or min(data0)<1:
        return
    d0=[16*k+j for k in data0 for j in range(16)]
    busy=set(d0)
    for p in pattern[:2]:
        busy.update(range(16*p[4],16*p[4]+16))
    n,(g,a)=pattern[3][:2]
    b0=176*(n%128)+22*g+2*a
    busy.update([b0,b0+1])
    for p in pattern[2:]:
        for i in p[2:4]:
            sl = next(b for b in range(4) if 110*b//4<=i<110*(b+1)//4)
            b1=128*(i-110*sl//4)+2*(p[5]//2)
            busy.update([b1,b1+1])
    r0=2300
    ptr=268288+176*n+22*g+2*a
    setup={16*r0+2*g,16*pattern[2][4]+pattern[2][5]//16*2+pattern[2][5]%2,16*pattern[3][4]+pattern[3][5]//16*2+pattern[3][5]%2}
    if busy & setup or len(setup)!=3:
        return
    for j in js:
        for h in range(10):
            off=1024*h+j
            if off in setup:
                return
            busy.add(off)
    zs=[j*3%512 for j in js]
    if 0 in zs or len(set(zs))!=6:
        return
    picks=[]
    for u in t:
        good=[]
        for h in range(4,10):
            p=80*u+8*h
            if (3312+p)//512 not in range(6,12):
                continue
            if p in setup or p+2400 in setup:
                continue
            if (3312+p)%512==0:
                continue
            good.append(h)
        if not good:
            return
        h=rng.choice(good)
        picks.append(h)
        busy.update([80*u+8*h,2400+80*u+8*h])
        zs.append((3312+80*u+8*h)%512)
    if len(set((3312+80*u+8*h)//512 for u,h in zip(t,picks)))!=6:
        return
    if len(set(zs))!=12:
        return
    a2={1024*h+j for h,j in zip(picks,js)}
    if (a2 & (set(d0)|{b0,b0+1})) or (busy & setup):
        return
    a3={512*h+z for h in range(8) for z in zs}
    if a3 & (busy|setup):
        return
    return dict(s1=pattern,s2=pulse,t2rows=picks,zs=zs,root_column=r0)


if __name__=='__main__':
    rng=random.Random(208)
    C=choices()
    for _ in range(300000):
        plan=addresses([rng.choice(z) for z in C],rng)
        if plan:
            print(json.dumps(plan))
            break
    else:
        print([len(x) for x in C])
        print([set((u[0],w[0]) for *_,(u,w) in c) for c in C[2:]])
