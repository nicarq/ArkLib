# Predictable prices for the response off-diagonal blocks

Use the original earlier good subprobability of energyS.md and the eleven donors there. Keep its mask overlap, signed autocorrelation and occupancy exclusions. No uniform T₂, B₂, V₂ or endpoint is needed here. Let Jₒ be the contribution to J of gramprice.md from the ordered pairs of distinct rows among rows 0…5. In that definition R includes subtraction of 23X. This step only handles Jₒ.

There are two prices T below. Each satisfies, for fixed t>0,

    E 1_good exp(t(Jₒ−T)) ≤ 1.01².

This is a cost on the actual selected law, so in gramprice.md one can give the factor weight v/t by Hölder when t>v, leaving vT in the remaining exponent, under the remaining weight. The indicators may be narrowed. The bound uses the response data of the actual proposal to compute T. In particular it does not permit conditioning a dependent opening or the other Gram blocks on T at no cost.

## Conditional second moments

As in energyS.md pay 1.01 for L2 first selection and 1.01 for the eleven-row grid. Hold the other cells and prospective masks fixed. Drop acceptance and use an unrestricted high quotient throughout, agreeing on passing inputs. At each of 1024 independent k positions write l,m,h for the 128-vector digits of the unrounded response z. Put e=(−l−16m−8.5)/256, h=z/256+17/512+e. Use K,nᵢ,gᵢⱼ,G and V as in high4.md with just these eleven donors. One may replace V by its minimum with the maximum over i of

    1/12 + .102 G^nᵢ + .17 G^1364 + 126·.00011 + .00074
         + 2·.1612² ∑_{j≠i} (G^(nᵢ+nⱼ+2gᵢⱼ) + G^(nᵢ+nⱼ−2gᵢⱼ)).

This is its same absolute row estimate before interpolating. The two residual prices are checked in martcov.py. Use python3 -B martcov.py beside the terminal files.

The low covariance has norm ≤22 by column4.md. Each lᵢ has mean −.5. For m, the centered sawtooth m+.5 on the 256 residues has Fourier amplitudes 1/(32 |sin(πu/256)|) except at multiples of 16, where they vanish, by first differences. Their sum is <28. The four amplitudes at ±1,±127 are ≤2.58,2.58,.032,.032, so |E mᵢ+.5|≤5.224 G^464+28 G^1364<.5. For l+.5 the amplitudes are 1/(2 |sin(πu/256)|) on nonzero multiples of 16 and zero otherwise, of sum <15.

The cross covariance of l and m has norm ≤1.2. At one site sum the amplitude products times G^464 when the sum frequency reduces to ±1 modulo 128 and G^1364 otherwise. No frequency reduces to zero modulo 128. This gives <.404. At two distinct sites first take l frequencies other than 128. There are at least 341−239 unmatched l taps, each of residue magnitude ≥16 modulo 128. Each such singleton or packed pair has at least one resulting coefficient of absolute residue ≥8 modulo 256, since in a pair adding or subtracting the two results recovers twice the original tap. This pays at least 32 per unmatched tap, allowing two per pair. Thus these terms cost ≤15·28 G^3264. For l frequency 128 with m frequency ±1, each donor has one odd l coefficient after packing by odd support, hence a resulting frequency within two of 128. Its characteristic costs ≤1/15 by the sine bound. At ±127 the unweighted G^341 bound applies as l has residue zero modulo 128, and all other m frequencies pay G^1364. The combined distinct-site bound is therefore

    15·28 G^3264 + .5(6/15^11 + 2·.032 G^341 + 28 G^1364).

Both absolute row and column sums are <1.2 as verified by martcov.py. From 256 Cov(e)=Cov(m+l/16) one obtains ‖Cov(m)‖≤256V+.15. Also ‖Cov(z/256)‖≤κ=42.5K/65536 by packing and the donor variance 85/4.

## Revealing positions

Expose k in any fixed order, replacing each unexposed digit by its exact conditional mean over its independent donor inputs. Means can be computed by the one-coordinate characteristic products with the non-donor shifts. Let H be the resulting off-diagonal part of R on the six rows just before the current exposure, with initial squared Frobenius norm J₀. The three digits d=0,1,2 go to row r and column j by 512r+j=3k+d. They have distinct columns even when crossing a row boundary. Every off-diagonal product in one column therefore uses distinct k, so H is the conditional expectation and

    Δ=H_next−H=∑_d L_d(digit_d−E digit_d)

for predictable real linear maps L_d into the Frobenius space. Define upper bounds a_d≥‖L_d*H‖, b_d≥‖L_d‖_F² and o_d≥‖L_d‖², in the same units as R. Put

    r(a)=√128(7.5a₀+8a₁+(.52+7.5√(22K)/256)a₂),
    u(a)=(√22(a₀+a₁/16)+√V(16a₁+a₂)+√κ a₂)²,
    B=(√(22b₀+(256V+.15)b₁+2.4√(b₀b₁))+(√V+√κ)√b₂)²,
    D=r(√o)².

Then |〈H,Δ〉|≤r(a) and E〈H,Δ〉²≤u(a) conditionally. These use the digit ranges, the centered e radius .52√128 of high4.md, and the centered z radius ≤7.5√(11·128)√(2K) by the donor box. Use the triangle inequality in L² with the centered identities m=−16e−l/16 and h=z/256+e. Also ‖Δ‖_F²≤D and E‖Δ‖_F²≤B, using the cross covariance bound inside the joint l,m square and the L² triangle inequality for h.

For each k put

    c_k(t)=u(a)(exp(2t r(a))−1−2t r(a))/r(a)²,
    q_k(t)=B(exp(tD)−1)/D,

with the limits at zero arguments. These bound the conditional log moments for 2t〈H,Δ〉 and t‖Δ‖_F² respectively by the increasing exponential remainder and the secant. Use one of

    T=J₀ + ∑ ‖Δ‖_F² + ∑ c_k(t)/t,
    T=J₀ + ∑ (c_k(2t)+q_k(2t))/(2t).

Indeed Jₒ−J₀ telescopes as ∑(2〈H,Δ〉+‖Δ‖_F²). For the second price use conditional Cauchy at each step. Iterated expectation gives the stated bounds after the two comparison factors. The first retains the realized sum of squares. The second has only predictable terms, though their sum still depends on the revealed path.

## Fourier computation

Use the unnormalized evaluation at odd frequencies f=1,3,…,31 plus 64 times 0,…,3 and include conjugates by doubling. For one digit with address (r,j) use s≠r and g in the same quartet as f. Let y=(1.75 if f=g else −.25) times the current physical entry of row s column j evaluated at g, divided by 10⁶. Write e_f=∑_{s,g}|y|², c_f=∑_{s,g} conj(H_{rf,sg}) y. Then valid choices are

    a_d²=2048 ∑_f |c_f|²,    b_d=896 ∑_f e_f,    o_d=512 max_f e_f.

Each change adds the conjugate packed digit evaluation times y and its Hermitian transpose. Conjugate frequencies and the transpose give factor four in the inner product and squared norm. The real sine and cosine rows have squared norm 64 and are orthogonal over representatives. Packing has squared norm two, while its complex evaluation row has squared norm 224 by the singleton and pair counts. This proves the three formulas.
