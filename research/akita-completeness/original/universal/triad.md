# Three distinct tiles at L3

This removes the **separate maximum of 72,000** in the mixed test and the need for a fourth jointly priced column in universal/fourdraw.md. There is one remaining integral on three distinct tiles. It uses the actual law with arbitrary input rank. Its upper bound is open. Large singletons still contribute through the joint score. This gives no bound on the probability of a large singleton in isolation.

Use the fresh submeasure through the original first three passages S in universal/outputlaw.md. Fix the request and query before the common setup, and use Vⱼ, the structural flag eⱼ and prices Pⱼ of rotationgain.md. In particular V includes the 224 binary allowance in the specified columns. For a nonstructural column charge single.txt even if the actual product vanishes. Off one exceptional mass of .00049 · 2⁻¹³⁶, on S,

    p₃ < 1/40  implies  ∑ⱼ Pⱼ > 499.2.

A short deterministic version uses yⱼ = 10⁹Pⱼ − bⱼ where b is 778520110 on type 9 and 1794691217 on type 10. For the three largest values on the full set of columns the right side implies

    y₍₁₎ + y₍₂₎ + 510 y₍₃₎ > 19304015120.

Indeed every omitted entry is at most the third. The mixed sufficient region forces y₍₃₎≤0 and each first entry at most 9487696616, which rules out this inequality. The following stronger averaging method has quantitative bounds for part of the real distribution.

## The remaining integral

Write uⱼ=.8 for j≥80 and 1.92 for j<80, Iⱼ=1{j<80}. Group columns by a=171j mod 512 in the five half-open intervals cut at 0,64,192,320,448,512. For class g set w_g=∑ᵢ∈g uᵢ/499.2 and qⱼ=uⱼ/(499.2 w_g). For every column put

    Lⱼ = Dₐ + Dₐ₊₅₁₂,
    Tⱼ = Vⱼ − Lⱼ − Δ Iⱼ + η eⱼ,
    Xⱼ = r^((Lⱼ − A)₊),   Bⱼ = r^((Tⱼ − R)₊).

Here D is the actual L2 low digit energy of one cell. Middle and high pairs in V occur at a−171 and a−342 modulo 512, respectively, by columns.md. All nine addresses across three columns are distinct because each class spans less than 170. Restrict ordered triples to distinct tiles ⌊j/8⌋. There is no division by the probability of distinctness.

| Parameter | First choice | Second choice |
|---|---:|---:|
| r | 1.0061 | 1.0053 |
| p | 37 | 32 |
| c | 1.15 · 2⁻⁴⁸¹ | 2⁻⁴¹⁸ |
| f | .345 | .325 |
| d | 1.13 | 1.145 |
| Δ, η | 5320, 1690 | 5299, 1686 |
| A, R | 10360, 37970 | 10350, 37660 |
| F_g in interval order, units 10⁻⁹ | 256641401, 428127519, 372017398, 444866159, 418651573 | 266964981, 438828003, 382866943, 455479164, 429393151 |
| Sufficient upper bound H | 16,669,430,910 | 593,377 |

Either column of the table works on **every input**. Choose one before setup. With no extra information take G to be the whole space. One may also take G to be the common good set below. The remaining sufficient hypothesis is

    E_fresh [ 1_S 1_G ∑g (w_g/F_g) ∑distinct tiles i,j,k
                   (qᵢ Xᵢ Bᵢ)(qⱼ Xⱼ Bⱼ)(qₖ Xₖ Bₖ) ] ≤ H.               (1)

The table allows the full cost of excluding G. The weights use the original class distribution including all three placements in each order. Equation (1) can use the actual integral averaged over the passing root proposal.

### Why it suffices

Set xⱼ=max(f,Pⱼ/uⱼ). At the least integer in each bin, triad.py checks (Pⱼ/uⱼ)^p ≤ c r^(Vⱼ−Δ Iⱼ+η eⱼ) if the ratio exceeds f. Checking the final saturated bin covers all higher energies. Also f^p ≤ c r^(A+R). Hence

    xⱼ^p ≤ c r^(A+R) Xⱼ Bⱼ.

The lower bound proved below gives ∑g (w_g/F_g) ∑distinct ∏ qⱼ xⱼ^p ≥ .8 whenever ∑ⱼPⱼ>499.2. The fresh bad mass is therefore at most

    fee + (c r^(A+R))³ H / .8 ≤ .992 · 2⁻¹³⁶.

This is the third-level fresh target, before the remaining nonce accounting of DrawLaw.lean. The checker uses fee equal to the price exception plus the indicated exact union bound for G.

### A lower bound for ordered triples

Inside each class merge its columns by tile. Give each tile i its combined weight aᵢ and the corresponding weighted mean zᵢ of x. Jensen's inequality shows that using zᵢ^p in the distinct-tile sum is a lower bound. The resulting class mean m is unchanged. The argument also applies with single columns as the sampling units.

On any set remaining after removal of 3−k units, use the original aᵢ and the normalized mean m of those remaining. Their mass W is at least Wₖ, one minus the sum of the largest 3−k original weights. For k=1, Jensen gives W₁ m^p. For k=2,3 write

    hᵢ = aᵢ/(Wₖ−aᵢ),     γ = 1 − maxᵢ hᵢ (d−1),
    bₖ = min( Wₖ γ^(p(k−1)),
              minᵢ min over y=d, 1+(1−f)/hᵢ of
                 k aᵢ [y (1−hᵢ(y−1))^(k−1)]^p ).

In each case γ>f. The k-fold ordered sum is at least W₁ b₂ ⋯ bₖ min(m,m^k)^p. To prove this, if every yᵢ=zᵢ/m<d, deleting any i leaves mean m′≥γm. Thus min(m′,(m′)^(k−1))≥γ^(k−1) min(1,m^(k−1)). Sum the inductive bound after each first draw and apply Jensen.

Otherwise keep just tuples containing a fixed i with yᵢ≥d, with all k placements. The remaining mean obeys m′≥max(f,m(1−hᵢ(yᵢ−1))). Put b=max(f,1−hᵢ(yᵢ−1))≤1. For m≤1, m′≥mb. For m≥1, m′≥b. Thus the retained factor after taking a p-th root is at least min(m,m^k) yᵢ b^(k−1). The minimum of y b^(k−1) from d to the floor switch occurs at an endpoint by log concavity. It increases thereafter. This proves the induction. F_g is W₁ b₂ b₃ rounded down to 10⁻⁹.

Finally for all m≥0,

    min(m,m³)^p ≥ .8 (1 + 2p(m−1)).

Where the right hand side is positive, divide m^a by the affine term without .8. Its minimum for a=p or 3p occurs at a(2p−1)/(2p(a−1)). Both rational checks pass. Summing with weights w_g proves the claimed lower bound with no cost proportional to the number of classes.

## Which factors are already controlled

Use the paired comparison in universal/tiltedsource.md. On the first choice each class may have its own grade 4+4, 4+2 or 2+4, counting the late pairs and disjoint earlier groups defined there. On the second choice use 2+2. These grades are only needed for the following quantitative estimate. Fix all choices and lists before setup, for each passing root proposal. G keeps the common good rank tests and for every set of k=1,2,3 columns of its class the caps on ∑(Lⱼ−9632) below.

| Grade | Caps | Upper bound on E_fresh [1_S 1_G XᵢXⱼXₖ] |
|---|---|---:|
| 4+4 | 9101, 13803, 18251 | 307 |
| 4+2 or 2+4 | 9426, 15039, 20422 | 307 |
| 2+2 | 10256, 17454, 23427 | 50 |

Each cap costs at most 2^(−bₖ) per subset, with b=(157,161,165) or (157,161,160) on the second choice. Thus fee adds 2⁻¹⁶⁸ plus ∑g ∑ₖ binom(|g|,k) 2^(−bₖ) to the price cost. The fees are below .00365 and .06760 in units of 2⁻¹³⁶. For each grade use the signed moment bounds and nonnegative Taylor test of tiltedsource on the original submeasure, using upper bounds .0060815 and .0052861 on log r. The program uses the same first three orders and split points as that grade. The only final change is to expand ∏ (1+r^(Lⱼ−A)), which dominates the actual product of the X factors. Every k-column term is bounded by the corresponding exponential estimate times r^(−k(A−9632)). The resulting real comparison holds on (1) with the B factors omitted.

For scale only, let J be the largest value of

    1 + r^(1024−R−Δ I+η e) h^(7+I−e),
    h = (∑₋₈≤d<8 r^(d²)/16)³² (∑₋₈≤d<8 r^(2d²)/16)⁹⁶.

This charges one independent packed plane for each remaining full plane, with a fixed allowance 1024. It gives J≤6.509 and J≤2.823 respectively. The bounds H exceed 307 J³ ∑w_g/F_g by a factor above 74,000 and 50 J³ ∑w_g/F_g by a factor above 200, respectively. This only measures the available margin in (1). The actual B factors include dependent middle, high, opening, image and binary data sharing the same setup and the same first-pass choices. Applying the reference to them would assume the missing step.

Replay with original/universal, original/l3, original/terminal, original and the script directory on PYTHONPATH. Run python3 -BP triad.py. The file single.txt is read beside the checker.
