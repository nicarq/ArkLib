# A pre-L2 price for the full initial off-diagonal matrix

Use radial.md with v=.0058, the good law of energyS.md, and the bounded removals in bprice.md and signtier.md. Use the notation of those notes and selfgrad.md. This version pays the entire middle-mean correction. Run biasprice.py with those checkers.

All the additional sufficient conditions in this step concern X₂ with the eleven donor rows replaced by their means. Use the full 3840 potential sites, before drawing the L2 supports or signs. Take h₀,L,S and Pₕ as in signtier.md and Lₕ=Top((‖Pₕuᵢ‖²)ᵢ). Require

    h₀≤13.5,   L≤2.6,   Lₕ≤.004,   S≤.16.

Use the six sets of D_{rf} matrices in the computation of S in signtier.md. Here f labels one of the 64 odd frequency representatives, with first frequency 1. Put T_{rf}=D_{rf}D_{rf}*. Require

    f=1        tr T_{rf} ≤ 87000,   ‖T_{rf}‖_F ≤ 43000,
    other f    tr T_{rf} ≤ 50000,   ‖T_{rf}‖_F ≤ 11500.

On that earlier subprobability, set t=v/.24. With B the actual averaged trace of bprice.md,

    E 1_good exp(t(Jₒ−B−2t(A+F)−72)) ≤ 1.01².

In particular in radial.md give this estimate weight .24 and bprice.md weight .06. The log charge is at most

    .24 log(1.01²)+v(72+139−192),

retaining v(J−Jₒ+2t(A+F)) in the remaining .70 weight. For example, a bound on the retained statistic by 150 gives a total log charge <.986. There is no proof of the extra pre-L2 conditions or of that residual bound on arbitrary histories here.

## Initial cells

At the fixed prospective masks write dₖ=E mₖ+1/2 for the 128-vector middle correction at k. Use the digit laws and packing of martcov.md. For each of the 512 columns and six rows the initial cells are made of the following parts

    b   fixed low and middle M=pack(−1/2), fixed high −cM with c=17/256,
    y   high cells only, pack(z̄ₖ/256),
    d   middle pack(dₖ), high −pack(dₖ)/16, low zero.

Here z̄ is the raw response at donor means. The constants agree because E l=−1/2. The initial off-diagonal matrix at b+y is H* of signtier.md. For arrays a,b write G(a,b) for the ordered off-diagonal matrix of the weighted products, with no shifts. An entry from rows r≠s and representative f and its quartet partner g is

    w_fg ∑ⱼ conj(â_{rjf}) b̂_{sjg},    w_fg=(1.75 if f=g else −.25)/10⁶.

The squared norm sums over these entries with factor two for conjugates. For any packed cell, the sum of representative powers is 64 times its physical energy. Also |M̂_f|≤57 by projection.md. Define

    R_b=G(d,b)+G(b,d),     R_y=G(d,y)+G(y,d),     R_d=G(d,d).

By the middle Fourier series of martcov.md, the size per logical entry from ±1,±127 is ≤5.224 G^nᵢ with G=.993612 and nᵢ as there. The rest is ≤a=28 G^1364. Split R_b into R_main and R_rest by these two groups. In energy calculations use the logical weights δᵢ equal to one when i is divisible by four and two otherwise. The chord in sᵢ=682−nᵢ between 0 and 218 gives, with α=341/872,

    e=7.14 ≥ 224[(1−α)(5.224 G^682+a)²+α(5.224 G^464+a)²],
    b₀=224·5.224²[(1−α)G^1364+αG^928].

In particular each packed middle correction has squared norm ≤e. The same bound excluding the remainder is b₀. This uses the exact weighted singleton average in energyS.md.

## Two deterministic product bounds

Put Yᵣ=max_f ∑ⱼ |ŷ_{rjf}|². By the definition of D_{rf} each sum is ‖D_{rf} c₂‖² for the original prospective mask vector. We have

    ‖R_y‖² ≤ 2.04·10⁻⁶ ∑ᵣ Yᵣ,
    ‖R_d‖² ≤ .244.

Indeed, for one column with a high y in row r, there are two other rows with middle corrections at those columns, and one other high row with factor −1/16. Within each such pair there are at most 171 positions. By Cauchy in the column sum, then summing over the correction frequencies, each partner costs at most 171·64 e·3.25 Yᵣ/10¹² before conjugates and its role multiplier. The two directed middle partners do not overlap their transposes, since the role difference modulo three changes sign. The high-to-high block uses the triangle inequality with its transpose. This gives 8·171·64 e·3.25(1+1/256)/10¹² as coefficient.

For R_d a single role on each side over at most 171 positions contributes ≤3.25(171·64e)²/10¹² per ordered row pair before conjugates and the multipliers, by the same Cauchy bound. On the one paired block in each row use the triangle inequality on middle-middle and high-high for a total multiplier 1+1/256 in norm. The four other blocks each have only one nonzero directed interaction, at multiplier 1/16. This gives the bound after multiplying by six rows and two for conjugates.

## Baseline and phase estimate

For either middle or high positions of a row take the mean logical dₖ over those positions, without the high multiplier. If the average over the six rows of the packed squared norms of these cell means is ≤b for each role, then

    ‖R_b‖² ≤ C b,
    C = 4·171²·64·3.25·57²·6(√(2+2(1+c)²)+√(2(4+c²))/16)²/10¹².

The same estimate holds with b a convex combination of these two role averages, with mixture weights proportional to the two square-root terms in parentheses. To verify it, the middle-only contribution paired with its same-class neighbor has multiplier one against the fixed mean in each direction. Cauchy with the transpose costs two on each of the two directed terms. For the unpaired edges orient each pair so the middle sees a low. Then the other direction sees a high, giving an entry x−cy. Bound its square by (1+c)(|x|²+c|y|²). Each row is the low-seeing orientation twice and the high-seeing orientation twice. The sum therefore costs 2+2(1+c)² for that row, after separating conjugates and transposes. For the high correction the partner multipliers are 1,1,1,1,−c, giving 2(4+c²) by Cauchy with the transpose. The role counts are at most 171. Use Parseval on each mean, the quartet squared weight sum and |M̂|≤57. Finally use the triangle inequality across the two contributions and weighted Cauchy to obtain the stated convex combination. In particular

    ‖R_rest‖+‖R_d‖ ≤ √(C·224) a + √.244 < .60,
    C b₀ < 16.6.

For the last rounded inequality with .60 the checker uses the unrounded bound for R_d. Define X=‖R_main‖²/16.6. On the comparison law after first-selection domination and donor replacement,

    E 1_good exp(20 X) ≤ exp(2.94).

Here are details. At each fixed role and row, split the positions by floor(k/16) modulo three. Each class has at least 48 positions, by enumerating floor((3k+d)/512)=r with d=1 or 2. Replace each class by a uniform subset of 48, using Jensen on the averages and successively on their squares. At a logical entry i the main contribution is the sum of two cosines (frequencies 1 and 127) with total amplitude at most 5.224 G^nᵢ. The amplitudes and offsets are fixed given the donor masks. This follows from the product characteristic for zₖ and its non-donor translation. Thus by Cauchy and Jensen, normalizing by b₀ and using the two role weights, the exponential is bounded in expectation by the worst price of exp(20 U²), for U the mean of one such cosine on the 48 positions. Include a zero term when the mass of the convex combination is less than one.

Use the character calculation of phasegrid.md with v=0, b=1/4 and just the four pure low Z₁ rows on the strong lift. As there, remove irrelevant shifts and take absolute values **after** averaging the non-donor signs. This permits using the earlier comparison of lowgrid.md for just those four rows. At 127 the doubled frequencies reduce to the negatives of those at 1. For clarity, at each retained support let a=.9747, and let j have distribution given by the coefficients of

    (.75+.06425x+.18575x²)^124.

The support chord of phasegrid.md with H=1 and four rows gives precisely this polynomial after averaging the supports, with x=a^T. The moment expansion over the 48 positions has the following bound for every m≤128. Given j, set v=a^j. The contribution of multiplicities 0,1,2,3,4,… at a single position is bounded respectively by

    1, v, (1+v⁴)/2, v, 1, 1, … .

These are the sign-orientation averages used in phasegrid.md. Discard the corresponding characteristic factor at multiplicities at least four. Average the multinomial product of these single-site bounds for m independent uniform choices of position, then average over j. This bounds the m-th moment of U apart from the common comparison density, and only even m are used. The routine combine computes these bounds for the mean of independent groups of choices by the binomial formula, rounding upward. Sum through order 64 for exp(20 U²), bound the remaining tail by the exponential series using |U|≤1, then apply the single earlier density 1.01·1.05·1.000000005 as in energyS.md. The low-grid exceptions have already been removed. This calculation does not require uniform phases conditional on arbitrary X₂ data.

## High response and sign moments

Set p=.525u. If tr T≤x and ‖T‖_F≤y and py<1, the log moment of ‖D c₂‖² at u is at most

    [p x−log(1−py)−py]/2.

Apply the original prospective mask proxy and the Gaussian determinant bound. The real matrix Re(D*D) has the same trace and no larger Frobenius norm than D*D. For every term of degree j≥2 in the determinant series use the j-th power of the Frobenius bound. At each r use u=38·10⁻⁶ on the first frequency and u′=140·10⁻⁶ on the other 63. At threshold b=57000 one has

    E exp(u Yᵣ) ≤ exp(ub) + E exp(u‖D_{r1}c₂‖²)
                    + exp((u−u′)b) ∑_{f≠1} E exp(u′‖D_{rf}c₂‖²).

This is below exp(2.70) by the tests above. It also applies to the average of the six Yᵣ by Jensen. For H* itself use signtier.md with t=.043 in that calculation only, using Lₕ≤.004 directly instead of .01L. With the powers in sign() the log price at this tilt is ≤26·.043. Keep the X>212 removal of signtier.md for its own sign statistic, unrelated to X here.

## Assembly

Use the same selection and donor-grid order as signtier.md. After the conditional comparison of selfgrad.md the remaining factor for the initial square, before subtracting 72, is exp(t J₀). By weighted Cauchy,

    J₀ ≤ 1.4‖H*‖² + 6.55·16.6 X + 10.3·2.04·10⁻⁶ ∑ᵣ Yᵣ + 28·.60²,

since the reciprocals of 1.4, 6.55, 10.3 and 28 sum to at most one. Apply Hölder internally with weights .189/.24, .0316/.24, .0194/.24 for the three random factors. The first tilt is ≤.043, the next ≤20, and the final tilt on the average is ≤38·10⁻⁶. Drop unused indicators separately only after these steps. Including the deterministic term gives

    .24 log E 1_good exp(t J₀)
        ≤ v(26·1.4 + 28·.60²) + .0316·2.94 + .0194·2.70 < 72 v

on the comparison law. The two earlier factors 1.01 are external and applied only once in returning to the original law. No conditionally fresh data have been assumed after fixing a selected L2 proposal.
