import unittest
import itertools as it
import json
from collections import Counter
from random import Random
from layout import BIG_P, BIG_T0, ROWS, Q, ROOT, slot, slots, plane, placements, window, overlap, costs
from certificate import directions, certify

def rank(rows,q):
    pivots={}
    for row in rows:
        row=[x%q for x in row]
        for p in sorted(pivots):
            if row[p]:
                row=[(a-row[p]*b)%q for a,b in zip(row,pivots[p])]
        if any(row):
            p=next(i for i,a in enumerate(row) if a)
            pivots[p]=[a*pow(row[p],-1,q)%q for a in row]
    return len(pivots)

def pack(x):
    w=[0]*128
    for k,d in enumerate(x):
        i,c=divmod(k,4)
        b=i%16+64*(i//16)
        w[b+16*c]+=d
        if c:
            if i<16:w[b+128-16*c]-=d
            else:w[b-16*c]+=d
    return w

class Placement(unittest.TestCase):
    def test_offsets(self):
        r=placements()
        self.assertEqual([plane(160,0),plane(161,7),plane(162,0),plane(225,7),plane(226,0),plane(229,7)],
                         [(8,496),(8,511),(9,0),(9,511),(10,0),(10,31)])
        self.assertEqual([i for i in r['first_indices_of_covers'] if (3312+8*i)%512==0],[162])
        self.assertEqual([i for i in range(300) if 9*512<=3312+8*i<10*512],r['full_row'])

    def test_whole_root_support(self):
        all_blocks=set()
        for b in range(256,1024):
            words=range(16768+11*b,16768+11*(b+1))
            if 11*(b%128)<264 or min(x%256 for x in words)<120:continue
            self.assertEqual(len({x//256 for x in words}),1)
            self.assertIn(b,slots()[words[0]//256])
            self.assertTrue(all(x%256 not in BIG_P for x in words))
            all_blocks.add(b)
        self.assertEqual(len(all_blocks),306)
        self.assertTrue(1000 in all_blocks)
        self.assertEqual(len({43*r//5 for r in range(4,60)}),56)
        self.assertEqual({6*43*r%256 for r in range(4,60)},BIG_P)
        self.assertFalse(BIG_T0&BIG_P)

    def test_no_hidden_overlap(self):
        starts=[0,27,55,82,110]
        for a,b in it.product(range(10),ROWS):
            J=window(a,b)
            inv={slot(b,j):j for j in J}
            self.assertEqual(len({x//16 for x in inv})*16,len(J))
            self.assertFalse({(1024*a+j)//16 for j in J}&(BIG_T0|BIG_P|set(range(32))))
            _,delta=overlap(a,b,J)
            edges=set()
            for j in J:
                g=(1024*a+j)//2
                for lo,hi in zip(starts,starts[1:]):
                    if g//64>=hi-lo:continue
                    for side in (0,1):
                        pos=128*lo+2*g+side
                        if pos in inv:edges.add((lo,j//16,inv[pos]//16))
            self.assertEqual(bool(edges),bool(delta))
            self.assertLessEqual(len({e[0] for e in edges}),1)
            self.assertTrue(all(y-x==delta//16 and x!=y for _,x,y in edges))

    def test_no_cyclic_shortcut(self):
        self.assertEqual(sum((x-x)%5==0 for x in range(5)),5)
        self.assertEqual(sum((x-1)%5==0 for x in range(5)),1)
        self.assertEqual(len({(x-y,y-x) for x,y in it.product(range(3),repeat=2)}),5)

    def test_crt_inverse(self):
        rnd=Random(22)
        for i in (pow(2,(Q-1)//4,Q),-pow(2,(Q-1)//4,Q)):
            self.assertEqual(i*i%Q,Q-1)
            self.assertEqual(len({(a+i*b)%Q for a,b in it.product(range(-8,8),repeat=2)}),256)
            for _ in range(40):
                x=[rnd.randrange(-8,8) for _ in range(128)]
                w=pack(x)
                y=[(w[j]+i*w[j+64])%Q for j in range(64)]
                for t,c in it.product(range(16),range(4)):
                    v=y[t] if c==0 else ((y[t+16*c]+i*y[t+16*(4-c)])*pow(2,-1,Q))%Q
                    self.assertEqual(v,(x[t*4+c]+i*x[64+t*4+c])%Q)

    def test_shift_basis(self):
        for m in (1,2,3,4,15,16):
            for i in (2,3):
                S=[[int(j==2*k)+i*int(j==2*k+1) for j in range(2*m)] for k in range(m)]
                shifted=[[-v[-1]]+v[:-1] for v in S]
                self.assertEqual(rank(S+shifted,5),2*m-(m%2))

    def test_affine_prefix_count(self):
        q=5
        S=[[1,2,0,0],[0,0,1,2]]
        T=[[int(j%4==i) for j in range(8)] for i in range(4)]
        W=[[0,0,1,0,0,0,1,0]]
        W[0][4]=1
        V=T+W
        t0=rank(T,q)
        w0=rank(V,q)-t0
        profiles=[]
        for a in range(0,8,4):
            pi=[r[:a+4] for r in V]
            profiles.append(rank(pi,q)+2-rank(pi+[[0]*a+s for s in S],q))
        self.assertLessEqual(2*sum(profiles),t0+2*w0)
        mass=Counter()
        for x,y,z,w in it.product(range(3),repeat=4):
            v=[x,2*x,y,2*y,z+y,2*z+x*y,w-x,2*w+x]
            mass[tuple((v[k+4]-v[k])%5 for k in (1,2,3))]+=1
        self.assertLessEqual(max(mass.values()),3**sum(profiles))

    def test_scalar_dual_without_field_line(self):
        q=5
        dirs=[(1,0,0,0),(0,0,1,0)]
        for a,b in it.product(range(q),repeat=2):
            if (a,b)==(0,0):continue
            m=[]
            for u,v,w,z in dirs:
                m.append([a*u+b*v,2*a*v+b*u,a*w+b*z,2*a*z+b*w])
            self.assertEqual(rank(m,q),2)
            successful=sum(all(sum(i*j for i,j in zip(row,x))%q==0 for row in m)
                           for x in it.product(range(3),repeat=4))
            self.assertLessEqual(successful,3**2)

    def test_translation_identity(self):
        q=5
        true=Counter()
        ideal=Counter()
        for u,v in it.product(range(q),repeat=2):
            b=(u+3*v)%q
            true[b,(b*b*v)%q]+=q
            for y in range(q):ideal[y,(y*y*v)%q]+=1
        self.assertEqual(ideal,true)
        self.assertNotEqual(Counter((u,u) for u in range(q) for _ in range(q)),
                            Counter(it.product(range(q),repeat=2)))

    def test_windows(self):
        a,b=directions(0),directions(1)
        self.assertEqual(a['big_indices'],list(range(81,96,2)))
        self.assertEqual(b['big_indices'],[256,257,259,260,261,262])
        self.assertTrue(set(a['A3positions']).isdisjoint(a['Bpositions']))
        self.assertFalse(b['A3positions'])
        self.assertEqual((a['slack'],b['slack']),(9728,14848))

    def test_dimension_controls(self):
        c=costs(3,22,27)
        self.assertEqual(c['slack'],17408)
        self.assertLess(c['slack']-8*c['space']['T1'],0)
        self.assertLess(costs(3,22,30)['slack'],0)
        self.assertGreater(costs(3,22,27,True)['slack'],0)

    def test_full_arithmetic(self):
        b=certify()
        self.assertEqual(b['margin'],15872)
        self.assertEqual([x['ideal_bits'] for x in b['low_plane']],[182,174])
        self.assertEqual(json.loads(json.dumps(b)),json.loads((ROOT/'placement/bounds.json').read_text()))

if __name__=='__main__':unittest.main(verbosity=2)
