"""Step 6 check on toy moduli q = 16^J - c: exact max_{u!=0} |ghat_j(u)| and |(g_j^2)^(u)| by FFT
against the docstring formula  max|psi_r| * (1 + 16 c (2 + ln p)/q)."""
import math, sys
import numpy as np
def run(J, c):
    q = 16**J-c; m = (16**J-1)//15
    z = np.arange(-8*m+c, 7*m+1); assert len(z) == q
    v = z+8*m
    a = np.arange(16); sq = ((a-8)**2-21.5)**2
    psi_g = 1/(2*math.sin(math.pi/16)**2)
    for j in range(J):
        d = (v >> (4*j)) % 16-8
        g = d*d-(d*d).mean()
        mu = (d*d).mean()
        gh = np.abs(np.fft.fft(g))/q; g2h = np.abs(np.fft.fft(g*g))/q
        p = 16**(j+1)
        tail = 1+16*c*(2+math.log(p))/q
        top = max(abs((sq*np.exp(-2j*np.pi*a*r/16)).sum())/16 for r in range(1, 16))
        psi2 = (top+2*abs(21.5-mu)*psi_g)*tail
        print(f"q=16^{J}-{c} j={j}: max|ghat| {gh[1:].max():.6f} <= Gmax {psi_g*tail:.6f} : {gh[1:].max() <= psi_g*tail} | "
              f"max|g2hat| {g2h[1:].max():.6f} <= Psi2 {psi2:.6f} : {g2h[1:].max() <= psi2} | var {np.mean(g*g):.4f} |21.5-mu| {abs(21.5-mu):.2e} "
              f"mass(g) {gh.sum():.1f}")
for J, c in ((2, 5), (3, 3), (3, 99), (4, 15), (5, 99), (6, 99), (5, 3), (6, 3)):
    run(J, c)
