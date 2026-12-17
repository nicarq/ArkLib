from collections import Counter
from decimal import Decimal,localcontext
from fractions import Fraction as F
from itertools import combinations,product
from math import comb
import unittest
import bounds as b
import aligned
import blocks


def cumulant_moment(n,k):
    digit=[2*i*i-43 for i in range(-8,8)]
    mu=[F(sum(a**j for a in digit),16) for j in range(k+1)]
    cumulant=[0]
    total=[1]
    for r in range(1,k+1):
        cumulant.append(mu[r]-sum(comb(r-1,j-1)*cumulant[j]*mu[r-j] for j in range(1,r)))
        total.append(sum(comb(r-1,j-1)*cumulant[j]*(2*n+6*n*2**j)*total[r-j]
                         for j in range(1,r+1)))
    return total[-1]/2**k


class Carry(unittest.TestCase):
    def test_factor_degrees_and_injectivity(self):
        i=pow(2,(b.Q-1)//4,b.Q)
        self.assertEqual(i*i%b.Q,b.Q-1)
        for n in (128,2048):
            self.assertEqual(pow(b.Q,n//2,2*n),1)
            self.assertNotEqual(pow(b.Q,n//4,2*n),1)
        for t in (i,-i):
            for rd in (range(-4,4),range(-16,17),range(-64,64)):
                self.assertEqual(len({(x+t*y)%b.Q for x,y in product(rd,repeat=2)}),len(rd)**2)

    def test_root_boundary_chunks(self):
        slots={i:Counter() for i in range(110)}
        for block in range(1024):
            for group,plane in product(range(8),range(11)):
                pos=16768*8+block*88+11*group+plane
                slots[pos//2048][block]+=1
        singles=[]
        for k in range(65,109):
            self.assertTrue(all(v%8==0 for v in slots[k].values()))
            if 8 in slots[k].values():
                singles.append(k)
                self.assertEqual(set(slots[k].values()),{8,16,88})
        self.assertEqual(singles,b.geometry()['single_column_boundary_rows'])

    def test_colex_mixture(self):
        for n,k in [(9,3),(7,4)]:
            ranked=sorted(combinations(range(n),k),key=lambda c:sum(1<<j for j in c))
            for bound in range(1,len(ranked)+1):
                mixture={tuple(sorted((*v,*t))) for m,w,t in b.cylinders(n,k,bound)
                         for v in combinations(range(m),w)}
                self.assertEqual(mixture,set(ranked[:bound]))
        self.assertEqual(sum(comb(m,w) for m,w,_ in b.cylinders(128,31,2**98)),2**98)

    def test_packed_weight(self):
        for x,y in product(range(-8,8),repeat=2):
            self.assertEqual((x+y)**2+(x-y)**2,2*x*x+2*y*y)
        self.assertEqual(32*64+48*2*2*64,14336)

    def test_mgf_by_symmetric_polynomial(self):
        for data in [(0,1,2,3),(0,0,2,2),(2,4,4,4)]:
            u=F(101,100)
            cosh=lambda a:(u**a+u**-a)/2
            for k in range(1,5):
                actual=sum(u**sum(s*x for s,x in zip(signs,subset)) for subset in combinations(data,k)
                           for signs in product([-1,1],repeat=k))/(comb(4,k)*2**k)
                upper=(1+F(sum(x*x for x in data),4*16)*(cosh(4)-1))**k
                self.assertLessEqual(actual,upper)

    def test_chernoff_independent(self):
        with localcontext() as ctx:
            ctx.prec=80
            data=b.nonce()
            for r in data['rows']:
                j=r['level']
                nn=[5242880,524288,131072][j]
                total=Decimal(0)
                for i,x in enumerate(r['overflow']):
                    if j<2:
                        total+=nn*(-Decimal(x*x)/(2*[297795584,54560][j])).exp()
                    else:
                        t=Decimal(['0.018','0.0206'][i])
                        c=((16*t).exp()+(-16*t).exp())/2
                        fn=lambda n,k:(1+min(Decimal(1),Decimal(56)/n)*(c-1))**k*c**(31-k)
                        ref=sum(comb(n,k)*fn(n,k) for n,k,_ in b.cylinders(128,31,2**98))/2**98
                        total+=nn*(-x*t).exp()*max(fn(128,31),ref)**30
                self.assertTrue(0<Decimal(r['failure_per_10_billion'])-total*10**10<1)

    def test_128th_moment_two_methods(self):
        self.assertEqual(b.group_moment(2048,128),cumulant_moment(2048,128))

    def test_digit_weight_mean(self):
        m=sum(x*x for x in range(-8,8))
        self.assertEqual(F(m*8*7,16*4),301)
        self.assertEqual(b.group_moment(4,2),cumulant_moment(4,2))

    def test_disclosure_can_break_independence(self):
        q=5
        counts=Counter()
        full=Counter()
        for a,c in product(range(q),repeat=2):
            t=(a,c)
            y=(1+a*c)%q
            if c!=0:
                counts[c,y]+=1
                full[t,y]+=1
        self.assertEqual(set(counts.values()),{1})
        self.assertEqual(len(counts),q*(q-1))
        self.assertEqual(len(full),q*(q-1))
        self.assertTrue(all(sum(full[t,z] for z in range(q))==1 for t,y in full.copy()))

    def test_coding_affine_dependent_outputs(self):
        q=7
        for alpha,beta in product(range(q),repeat=2):
            if not (alpha or beta):
                continue
            fibers={}
            for u,v in product(range(q),repeat=2):
                z=(alpha*u+beta*v)%q
                x,y=divmod(z,3)
                fibers.setdefault(z,Counter())[(u*x+v*y)%q]+=1
            bad={z for z in range(q) if len(fibers[z])<q}
            self.assertEqual(bad,{z for z in range(q) if (alpha*(z%3)-beta*(z//3))%q==0})
            self.assertLessEqual(len(bad),3)

    def test_partial_observation(self):
        q=13
        for t in [5,-5]:
            self.assertEqual(t*t%q,q-1)
            self.assertEqual(len({(x+t*y)%q for x,y in product(range(-1,2),repeat=2)}),9)
        for u0 in range(q):
            d=(u0%3-1,(u0//3)%3-1)
            image=[((u0*d[0]-a*d[1])%q,(a*d[0]+u0*d[1])%q) for a in range(q)]
            for x,y in product(range(q),repeat=2):
                dual=Counter((x*f+y*g)%q for f,g in image)
                self.assertEqual(len(dual)==1,(y*d[0]-x*d[1])%q==0)
                self.assertTrue(len(dual)==1 or set(dual.values())=={1})

    def test_coefficient_differences_are_units(self):
        for n in [128,2048]:
            for i in [1,-1]:
                root=i*pow(2,(b.Q-1)//4,b.Q)
                self.assertEqual(pow(root,2,b.Q),b.Q-1)
                self.assertEqual(pow(b.Q,n//2,2*n),1)
                self.assertEqual(sum((x+root*y)%b.Q==0 for x,y in
                                     product(range(-128,129),repeat=2)),1)

    def test_local_rank_is_the_relevant_rank(self):
        q=5
        points=list(product(range(q),repeat=3))
        counts=Counter()
        for a,c,d in points:
            local=(a+c)%q
            outcome=(a*local+c*(local+1))%q
            counts[local,outcome]+=1
        self.assertEqual(len(counts),q*q)
        self.assertEqual(set(counts.values()),{q})
        per_full=Counter(((a,c,d),(a*(a+c)+c*(a+c+1))%q) for a,c,d in points)
        self.assertEqual(len(per_full),q**3)

    def test_edge_support_count(self):
        for n,q,i in [(4,17,4),(8,17,4)]:
            self.assertEqual(i*i%q,q-1)
            pairs=[(x,(x*i)%q) for x in range(q)]
            self.assertEqual(sum(1 for p in product(pairs,repeat=n//2)
                                 if sum(bool(x) for pair in p for x in pair)<=2),1+(q-1)*n//2)
        self.assertGreaterEqual(b.ranks()['edge_bits'],336)
        dual_count=2*comb(1024,64)*b.Q**64
        penalty=F(2**33,b.Q)**256
        self.assertGreater(dual_count*penalty/8**768,1)
        self.assertLess(dual_count*penalty*F(64**256,8**2048), F(1,2**1961))

    def test_aligned_window_by_addresses(self):
        for j in range(23,29):
            record=aligned.check(j)
            linear=set()
            for u in range(1024):
                t=(j*1024+u-15808)//128
                for i in range(256):
                    x=256*t+i-16768
                    if 0<=x<640*11:
                        linear.add(x//11)
            if record.get('zero'):
                self.assertFalse(linear)
            else:
                self.assertEqual(linear,set(range(*record['root_window'])))
                self.assertEqual(record['frozen_A2_rows'],
                                 [r for r in range(10) if set(range(64*r,64*(r+1)))<=linear])

    def test_coverage(self):
        c=blocks.report()['classes']
        self.assertEqual([len(c[k]['covered']) for k in ('arbitrary','aligned','tail_span')],[9,23,24])
        self.assertEqual(c['aligned']['remaining'],[6,7,8,9,14,15,29])
        self.assertEqual(c['arbitrary']['energy'],4041000)

    def test_selection_path_domination(self):
        for p,r in [(F(1,3),F(2,3)),(F(1,4),F(3,4))]:
            for n in range(1,6):
                scale=sum((1-p)**i for i in range(n))*sum((1-r)**i for i in range(n))
                self.assertLessEqual(scale,1/(p*r))


if __name__=='__main__':
    unittest.main(verbosity=2)
