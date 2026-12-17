"""Independent decimal evaluation, reusing earlier arithmetic inputs."""
from decimal import Decimal as D
from functools import lru_cache
from fractions import Fraction as F
from math import ceil, comb
import ten as j
from test_edges import side,truncated,val,moment

@lru_cache(None)
def recurrence(a,k,d):
    if d==0:return D(2)**(-a*k)
    return recurrence(a,k*2,d-1)+(comb(k,2)*D(2)**-127*recurrence(a,k-1,d-1) if k>1 else 0)

@lru_cache(None)
def d16():
    def avg(w,p):
        return sum((D(164*w*max(16-x,x)**2)/38192).exp() for x in range(p,16,2))/8
    return (sum(k*max(avg(w,0),avg(w,1)).ln() for w,k in [(1,32),(2,96)])-
            164*(D('0.55')+D(19152)/38192)).exp()

@lru_cache(None)
def anchor(b,i):
    x=D(38192*i)/10**6
    h=D(55)/100
    u=x*h
    old=val(j.r.anchor(b,i))
    if b<0:
        y=1+x*D('.638')**31+val(j.r.p.second(-b))*(u.exp()-1-u)/h**2
    else:
        v=[val(a)/D(38192)**k for k,a in enumerate(j.r.p.t.tail.moments(j.r.p.envelope(b,1)))]
        y=1+x*v[1]+x*x*v[2]/2+x**3*v[3]/6
        y+=v[4]/h**4*(u.exp()-1-u-u*u/2-u**3/6)
    return min(old,y+3*x*u.exp()*d16()/(8*(164-x)))

@lru_cache(None)
def partial(n,t,e,lost):
    q=D(2)**32-99
    Q=q**4
    m=D(1) if lost else D(2)**-e
    fail=64*(32 if lost else 64)*6*D(2)**24/Q
    full=(n*t*229712).exp()
    total=D(0)
    for a,price in [(11,D(1)),(7,fail),(5,fail/2**37),(3,fail/2**53)]:
        @lru_cache(None)
        def best(g,b):
            if g==256:return b*full
            k=128//g
            d=6-int(lost)-int(g>16)
            chi=price*(q**k-1)*((Q-1)/(Q-2))**(d+1)*recurrence(a,1,d)
            w=(moment(1,t*n*g).ln()/g).exp()
            options=[best(2*g,b),w*(b+chi)]
            if chi<b:
                c=(2*moment(1,t*2*g).ln()/(3*g)).exp()
                poly=b+n*c*(b*chi).sqrt()+chi*sum(comb(n,j)*c**j for j in range(2,n+1))
                options.append(poly*(n*moment(1,t*g).ln()/g).exp()+min(2*w*chi,best(g*2,chi)))
            return min(options)
        total+=best(16,min(m,price))
    return min(full,D('1.003')*total/m)

def check_numbers(case):
    n=case['row_count']-6
    den=D('1.001')
    for row in case['rows']:
        h,mode,e,p8,p11=[row[key] for key in ('h','mode','endpoint_bits','scalar8','scalar11')]
        x,y,w={4:(18,8,20),3:(18,4,24),2:(20,8,12),1:(18,4,24)}[h]
        ns,nw={4:(4,0),3:(3,0),2:(2,0),1:(0,3)}[h]
        d=100-y//4
        a=d-x
        prev=0
        for b,i,k,cost in row['bands']:
            t=D(i*a)/10**8
            u=t*100/x
            s=t*100/w
            ix=ceil(F(i*a,d))
            response=256*(a*anchor(b,i).ln()+d*anchor(b,ix).ln())
            images=14*(moment(2,u)+D(2)**-1500*(459648*u).exp()).ln()
            images+=4*(side(u).ln()+truncated(u,False).ln()+moment(2*n,u).ln())
            p9=den*(D(513)/512)**32*moment(1,t*100/y)
            ps=den*((D(9)/8)**16*moment(1,2*s).sqrt())**ns
            ps*=((D(3)/2)**16*moment(1,8*s)**(D(1)/8))**nw
            if p8:ps*=(D(9)/8)**8*moment(1,16*s)**(D(1)/16)
            if mode==1:ph=(D(257)/256)**8*moment(1,4*s)**(D(1)/4)
            if mode==8:ph=(D(65)/64)**8*moment(1,16*s)**(D(1)/16)
            if p11:ph=(D(9)/8)**4*moment(1,32*s)**(D(1)/32)
            if mode>0 or p11:ps*=ph+D(2)**-500*(2*s*114912).exp()
            value=(response+x*images+y*p9.ln()+w*ps.ln())/100
            value+=7*den.ln()+moment(4,t).ln()+partial(n,t,e,h==2).ln()
            count=49+9*n+ns+nw+int(mode>0)+p8+p11
            value-=t*(case['limit']-9805824-count*115248-((6+n)*9-count)*344960)
            bits=-value/D(2).ln()
            m=D(2)**(-prev-e)
            if b<0:m=min(m,D(2)**-e*val(j.r.p.challenge_mass(-b)))
            else:prev=b
            scaled=max(D(0),(11*bits-24)/12,(9*bits-6)/10)
            final=scaled-(m*D('1.009')*case['attempts']).ln()/D(2).ln()
            yield (k,cost),(max(0,int(bits)),max(0,int(final)))
