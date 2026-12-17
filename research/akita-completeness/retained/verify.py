from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb,prod
import json
import re

from charges import (Q,HERE,MIXED,FULL,SIX,BASE,LOW,IMAGE,LOW_CAP,CUTOFF,TABLE,columns,
                     kind,slopes,price_floor,rank_loss,limits)
from layout import footprint,retained,labels,SLICES
from choice import cheapest,direct,tile

def audit():
    names = set()
    for f in ("ChargesBySource","RowSpace","Setup"):
        src = (HERE/(f+".lean")).read_text()
        assert not re.search(r"\b(sorry|admit|axiom)\b",src)
        names.update(re.findall(r"^theorem (\w+)",src,re.M))
    assert len(names)==18
    for line in (HERE/"axioms.log").read_text().splitlines():
        name,ax = re.fullmatch(r"'Retained\.(\w+)' depends on axioms: \[(.*)\]",line).groups()
        assert set(ax.split(", "))<={"propext","Quot.sound","Classical.choice"}
        names.remove(name)
    assert not names

def span(rows,n):
    return {tuple(sum(a*r[i] for a,r in zip(coef,rows))%3 for i in range(n))
            for coef in product(range(3),repeat=len(rows))}

def row_support(L,a):
    return {x[2*a:2*a+2] for x in L if not any(x[:2*a])}

def dimension_checks():
    tests = [((1,0,0,1),(1,1,1,0)),((0,1,1,0),(1,0,0,1)),((1,0,0,0),(0,1,0,0))]
    for rows in tests:
        L = span(rows,4)
        for v in product(range(3),repeat=4):
            U = span((*rows,v),4)
            assert prod(len(row_support(U,a)) for a in (0,1))==len(U)
            for a in (0,1):
                assert len(row_support(U,a))*len(L)<=len(row_support(L,a))*len(U)
                for values in product(((0,),(0,1),(1,2),(0,1,2)),repeat=2):
                    k = sum(x in values[0] and y in values[1] for x,y in row_support(U,a))
                    rank = {1:0,3:1,9:2}[len(row_support(U,a))]
                    assert k<=max(map(len,values))**rank
    paired = span(((1,0,1,0),),4)
    assert row_support(paired,1)=={(0,0)}
    assert len({x[2:] for x in paired})==3
    for b in SIX:
        i = min(footprint(b))
        assert 0 in retained({(i,0)},b)
        assert 0 in retained({(i,0),(i,1)},b)
        assert 0 not in retained({(i,0),(i,1),(i,2)},b)
        for a in range(4,10):
            holes = {(i,64*a+min(s)) for s in SLICES}
            busy = {(i,64*a+j) for j in range(64)}-holes
            assert a in retained(busy,b)
            assert all(a not in retained(busy|{h},b) for h in holes)
    assert 0 in labels({(i,j) for i in (722,723) for j in range(640)},FULL)
    assert not retained({(722,j) for j in range(640)},27)

def distribution_checks():
    for n in range(1,7):
        for pairs in [((F(1,2),0),(F(1,2),2)),
                      ((F(1,4),0),(F(1,2),1),(F(1,4),2)),
                      ((F(3,4),F(3,4)),(F(1,4),F(7,4)))]:
            assert sum(p*r for p,r in pairs)==1
            delta = sum(p*max(0,r-1) for p,r in pairs)
            extra = 0
            for draw in product(pairs,repeat=n):
                p = prod(a for a,_ in draw)
                ratio = prod(r for _,r in draw)
                extra += p*max(0,ratio-4)
            assert extra<=8*comb(n,3)*delta**3
    n = 2**23
    assert 8*comb(n,3)*F(Q,2**64)**3 < F(1,10**8)

def packed_checks():
    root = pow(2,(Q-1)//4,Q)
    assert root*root%Q==Q-1
    base = range(-8,8)
    for source in (set(base),{a+b for a,b in product(base,repeat=2)},
                   {b-a for a,b in product(base,repeat=2)}):
        assert len(source)<=31 and max(map(abs,source))<=16
        for i in (root,Q-root):
            assert len({(a+i*b)%Q for a,b in product(source,repeat=2)})==len(source)**2
    edge = (comb(2048,128)*Q**128*F(1,8**1792)+
            2*comb(1024,64)*Q**64*F(1,8**1536))*F(2**33,Q)**256
    assert edge<F(1,2**336)
    assert 2*16*64==2048 and 8*256==16*128
    assert rank_loss()<F(1,2**277)
    assert 20*Q**64*F(33**2,1)**3072>=Q**1024
    assert 20*Q**64*F(31**2,1)**3072*2**277<Q**1024

def penalty(a,b,x):
    z = F(a,2*b)
    return b*(max(0,x+z)**2-z*z)

def verify_prices():
    for model in (MIXED,FULL):
        peak,joint = limits(model)
        counts = Counter(j for b in model.plan.blocks for j in columns(b))
        for t,m in {(kind(j),v) for j,v in counts.items()}:
            fixed,_ = price_floor(model,t,m)
            a,b,u = model.plan.linear[t],model.low_curve[t],model.plan.quadratic[t]
            dx,dz = LOW_CAP-LOW,CUTOFF
            cap = 2*dx+m*dz
            for end,price in TABLE:
                start = max(0,end-49)
                if start>BASE[t]+cap+peak:
                    break
                l,s,_ = slopes(model,t,m,start-BASE[t])
                charge = end if end<=BASE[t]+cap+peak else BASE[t]+cap+peak
                assert start<=charge
                for curve in (b,u):
                    assert s>=0 and penalty(a,curve,F(s-a,2*curve))==F(s*s-a*a,4*curve)
                assert price <= fixed + l*(start-BASE[t])-(l-s)*cap - F(l*l,4*model.beta) - (
                    2*F((s-a)**2,4*b)+m*F((s-a)**2,4*u))
            for x,z,y in product((-LOW,-50,0,500,dx),(-IMAGE,-200,0,300,dz),(0,200,5000,peak)):
                e = BASE[t]+2*x+m*z+y
                if e>=0:
                    assert TABLE[(e+49)//50][1]<=fixed+model.beta*y*y+2*penalty(a,b,x)+m*penalty(a,u,z)
        for i in (0,model.score//10,model.score//5):
            assert F(model.score-5*i,2)+(1+model.multiplier)*i+(1+1/model.multiplier)*441000000<=joint

def block_choices():
    for blocks in [(),(3,),(3,10,16,22,23,28),(0,1,4,5,10,13,16,23,25)]:
        start = [i%7-1 for i in range(512)]
        deltas = {b:[(13*i+5*b)%17-9 for i in range(80)] for b in blocks}
        best,chosen = cheapest(start,deltas)
        exact = min(direct(start,deltas,{b for b,v in zip(blocks,use) if v})
                    for use in product((0,1),repeat=len(blocks)))
        assert best==exact
    assert tile(3)==30
    start = [0]*512
    start[0] = 77
    d = [0]*80
    d[32] = -77
    assert cheapest(start,{3:d})==(0,{3})
    assert cheapest(start,{3:[-x for x in d]})==(5*77**2,set())

def profile():
    catalog = (HERE.parent/"refs/schedule-catalog.tsv").read_text().splitlines()[93].split("\t")
    assert catalog[:2]==["fp32_dense","final=30:1;precommitted="] and catalog[5]=="73231"
    doc = json.loads((HERE.parent/"witness/input/fp32_dense.aks").read_text())
    route, = [x["schedule"] for x in doc["rows"] if x["schedule"]["root"]["input_witness_len"]==2**30]
    for l,(n,w,r,dim) in zip([route["root"],*route["recursive_folds"]],[(1024,2560,1,2048),(110,256,1,2048),(30,1024,10,128)]):
        g, = l["params"]["groups"]["entries"]
        a = g["profile"]
        m = a["inner"]["matrix"]
        assert a["blocks"]["live_blocks"]==n
        assert m["input_width"]==w and m["output_rank"]==r
        assert m["security_route"]["Linf"]["ring_dimension"]==dim

if __name__=="__main__":
    audit()
    profile()
    block_choices()
    dimension_checks()
    packed_checks()
    distribution_checks()
    verify_prices()
    print("Checked rank increments, short coordinates, setup transfer, price steps and the pinned schedule.")
