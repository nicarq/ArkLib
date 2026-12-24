from decimal import Decimal as D, getcontext
getcontext().prec = 80
L2 = D(2).ln()
def lg(x): return D(x).ln() / L2
B = D("0.451487605665")
rows = ["0.003279282600","0.000000001500","0.008561429385","0.119194000000","0.089525291961","0.000000000001","0.001466622266","0.229019266418","0.000441711531","0.000000000001","0.000000000001","0.000000000001"]
print("rows sum == B:", sum(map(D, rows)) == B)
print("256 log2 B =", 256 * lg(B))
searches = 256 * (1 + 6 * 4096 + 498)
attempts = 256 * (1 + 6 * 4096)
print("searches", searches, "attempts", attempts)
eps_pow = D(searches) * D(-128).exp()
print("log2 eps_pow =", lg(eps_pow))
Dz = 262528 + 256 * 356992
print("D =", Dz, Dz == 91652480)
eps_samp = D(Dz) * (D(99) / D(2**32)) ** 8
print("log2 eps_samp =", lg(eps_samp), " per-draw log2:", lg((D(99)/D(2**32))**8))
Na = 256 * 75246 + 5 * attempts
Nb = Na + searches * 2**19
Nc = searches * 2**19 + 256 * 1411072 + 256 * 2**32
Hplan = searches * 2**19 + 256 * 1411072 + 256 * 1715
for name, N in (("a", Na), ("b", Nb), ("c", Nc)):
    ec = D(N) ** 2 / D(2) ** 257
    tot = B ** 256 + eps_pow + eps_samp + ec
    print(name, N, "log2 N =", lg(N), "log2 eps_coll =", lg(ec), "log2 eps(0) =", lg(tot))
print("log2 H(256) plan =", lg(Hplan), " code-only =", lg(Nc))
M0 = 2**32 - 1
ec = D(Nc) ** 2 / D(2) ** 257
tot = B ** 256 + eps_pow + eps_samp + ec + D(M0) / D(2) ** 161
print("eps(2^32-1) < 2^-129:", tot < D(2) ** -129, " margin/2^-161 =", (D(2) ** -129 - tot) * D(2) ** 161)
e0 = D(2) ** D("-162.050187")
for Q in (0, 2**40, 2**64, 2**80):
    dig = 3 * (D(Q) + D(Nc)) ** 2 / D(2) ** 257
    print("Q=2^%s" % (lg(Q) if Q else "-inf"), "log2 (Q+1)eps0 =", lg((Q + 1) * e0), "log2 eps_dig =", lg(dig), "log2 eps_ad =", lg((Q + 1) * e0 + dig))
# soundness figures
E = D(2) ** D("127.99999987")
print("log2 4095/|E| =", lg(D(4095) / E), " 8192/|E| share of 2^-114.48:", (D(8192) / E) / D(2) ** D("-114.48"))
print("L5 cap:", -(-11 * 1457283367 // 10), " radius log2:", lg(64 * 169 * 1603011704), " frac of 2^44:", D(64 * 169 * 1603011704) / D(2**44))
print("inner:", 262528 + 283136 + 43008 + 14592 + 8192 + 8064, " resp:", 131072 + 65536 + 32768 + 16384)
print("N_A*2111^2:", 32768 * 2111**2, 16384 * 2111**2, " 4096*63^2:", 4096 * 63 * 63, " q/2:", (2**32 - 99) // 2)
print("eps_dig(213) at Q=Qdig=2^64 log2:", lg((D(2**64) * (D(2**64) - 1) / 2 + 2 * D(2**64) * D(2**64)) / D(2) ** 256))
