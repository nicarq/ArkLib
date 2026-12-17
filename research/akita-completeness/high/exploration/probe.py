from math import *
rho=.638
def chaos(w,k):
 return min(1.,sum(comb(w,j)*rho**(2*(w-j)) for j in range(k+1))**.5)
def p(d):return max(chaos(max(0,2*d-4*l),2-l) for l in range(3))
def table(g):
 t=0;cnt=0
 for k in range(g,17):
  r=15//k
  b=254 if k==16 else 2*(930//(2*r*(31-r*k)))
  t+=(b-cnt)*min(86,(110*p(k)+(100 if k<=4 else 0))*sqrt(3));cnt=b
 return ceil(2*(86+127*(.25+52**2*chaos(31,2)*1.733)+t))
def calc(w,g):
 k=table(g)
 bits=0 if g==10 else floor(-log2(254*comb(128,g)*2**g*comb(30,g-1)/2**129))
 v=(sqrt(w)+sqrt(2*81685*152))**2+152e6
 x=(220-bits)*log(2)
 a,c=min([(.1,.5),(.08,.65),(.07,.81),(.06,1.11),(.05,1.8),(.045,2.52),(.04,4)],key=lambda y:y[0]*53816*w+y[1]*k*v)
 B=a*53816*w+c*k*v
 z=2*sqrt(x*B)+40000
 h=(w+11000000+2*z+sqrt(114688*w))/1024
 print(g,k,bits,a,c,round(sqrt(x/B)*1e9),int(z),int(h))
if __name__=='__main__':
 for g in range(1,11):calc(757000000,g)
