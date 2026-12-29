# Both response digits of the v bit planes

Use the same branch and notation as binary.md with c=190,191,192 instead. The first part of [vlaw](vlaw.md) supplies uniform v for **all** pivot choices h outside mass

    2⁻¹¹³⁶ + (2³²/q)²⁵⁶ (q¹²⁸ 2⁻⁷⁴²⁴ + 2q⁶⁴ 2⁻³⁷¹²) < 2⁻¹¹³⁵.

Only this first part is used. The 4096 negative bits of v have density at most (2³²/q)¹²⁸ relative to independent fair bits on good leaves. Apply this before any further observations and before L2 passage. Charge the bad leaves at the elementary kth moment k! (224·14336)ᵏ. The table is unconditional.

From Stock.suffix, the second Y compression bits start at offset

    128·2048+2·256·11+2·2048·11+2304·32+256·11=190·2048+256

in row 109. The preceding 256 entries and the following H bits are zero since D₀ vanishes. In c=192 these bits occupy positions 0,…,255, so the same 23-site argument as binary.md applies up to a cyclic relocation of the windows. In particular c=192 can use **exactly the binary.md bounds** and two-group multipliers. The smaller density absorbs the exception increment. The fair-grid bound on E h_k in binary.md is at least 2⁻¹²¹/100ᵏ. Indeed the first complete colex piece admits a pattern with exactly the first eight window sites occupied in the union, all positive, giving positive rounded cost on both digits. The density reduction exceeds 2⁻²⁶, so for k≤20 its saving exceeds 2⁻¹¹³⁵·14336ᵏ.

For c=190,191 the following **four-group** bounds hold at all offsets i. Here s0 and s1 denote the low and middle packed donors. The last two columns give the [direction](../universal/direction.md) multipliers in millionths, first with arbitrary other rows and then with no other nonzero row. Run python3 -B compression.py for the donor bounds and python3 -B ../universal/direction.py for the coefficients.

    k    s0 190    s0 191    s1 190    s1 191     mixed     alone
    4   1382355   1421449     14120     16191    245872    240083
    6   2028157   2044261     29522     32819    245872    237100
    8   2761900   2751425     49295     53711    245872    235559
   10   3601842   3562089     72107     77490    245872    235806
   12   4547257   4482724     97096    103304    245872    237484
   14   5589668   5505085    123700    130612    245911    239642
   16   6717157   6615611    151536    159050    246566    241425
   18   7918403   7801527    180329    188361    247344    242466
   20   9183716   9052370    209880    218360    248248    242766

## Four projections

Use h now for the time within a cell. Partition the odd l by l=±(2f+1) modulo 16, for f=0,1,2,3. Just as in binary.md, each group is stable under W and contributes input energy

    A_f=∑_{h,r} z_{f,h,r}²,   z_{f,h,r}=y_{h,r,0}/2+∑_{j=1}³ cos((2f+1)jπ/8) y_{h,r,j}.

Write T=∑ A_f. The same rounding of cosines with changes of sign and order gives integer projections Z_{f,h,r} satisfying

    |A_f−∑ Z_{f,h,r}²/D²| ≤ 7 T/D.

Define B_{f,h}=∑_r Z_{f,h,r}²/(D²−28D) and B_f=∑_h B_{f,h}. Then T≤∑ B_f, and

    A_f ≤ (1−28/D)B_f+(7/D)∑_j B_j.

The right vector is a convex combination of permutations of B. For independent unit exponentials e_f, the function a ↦ E(∑ e_f a_f)ᵏ is symmetric, increasing and convex on the nonnegative orthant. By [direction](../universal/direction.md) the kth moment to bound is thus at most

    (224·8)ᵏ E (∑_h F_h/8)ᵏ,    F_h=∑_f e_f B_{f,h}.

The same e_f are used throughout a cell. No independence between the times h is used.

## Moment polynomials at one time

Within one stride lane c=190 uses input positions [16,128) and c=191 uses [0,128). Let t be the number of active taps at this time and s the number of negative effective signs, absorbing the negacyclic wrap and the minus sign of the bits. Always 15≤t≤31. Each time has sixteen independent Binomial(t,1/2)−s responses on the fair grid. Use the same low and middle digit formulas as binary.md. For even k the checker computes upper bounds on

    U(t,s)=E_e E_bits F_hᵏ,   V(t,s)=E_e (E_bits F_h^(k/2))².

For one r, let c_j be the integer cosine numerators from binary.py. The four Z values in order 0,3,1,2 are A+C, A−C, B+E, B−E where

    A=c₀ y₀+c₂ y₂,    B=c₀ y₀−c₂ y₂,
    C=c₁ y₁+c₃ y₃,    E=c₃ y₁−c₁ y₃.

Function pairs computes the joint moments of each independent pair (A,B) and (C,E). To expand (A+C)^(2a)(A−C)^(2m−2a), use the coefficients of (1+x)^(2a)(1−x)^(2m−2a) in transform. Do likewise for B,E. Function moment multiplies by the multinomial coefficient of the four exponents of Z², divides by the denominator in B_{f,h} with the appropriate power and by 2^(4t), and rounds upwards in units 10⁻⁵. Equivalently the stored numbers upper bound the coefficients of the moments in e for one r.

Function square takes the moments of the sum of two independent copies by binomial convolution in degree and ordinary polynomial multiplication in e. Apply it twice for the four r values. With pair=True square instead multiplies the polynomial at half degree by itself, as needed in V. Average over e by multiplying each monomial by the product of the factorials of its four exponents. The low digit is periodic in s modulo 16. For the middle, s↦t+1−s negates all the digits in law by binomial symmetry, since floor((−1−x+8)/16)=−floor((x+8)/16). This preserves all four projection energies.

## Dependence across times

Fix the support and signs of the L1 mask and fix e. Use Jensen with exponent k/2 to bound

    (∑_h F_h/8)ᵏ ≤ (∑_h F_h^(k/2)/8)².

For distinct h,g, write t_h,t_g for active counts, m for the number of input sites used in both times in a lane, and R for the sum over those m sites of the products of the two effective signs.

Expand F_h^(k/2) in the orthonormal basis of products of centered fair signs on the sixteen lanes. In each lane absorb the h-specific signs into the input signs. Every function of this lane's signed bit sum is symmetric in the transformed signs since that sum is a constant plus half their sum. Its degree-j part uses the normalized symmetric sum of the products of j different signs, with denominator √binom(t_h,j). Take the tensor product across the sixteen lanes. The analogous basis for g has zero cross inner product unless the degrees agree in each lane, by independence of the underlying fair bits.

In degree one the absolute cross inner product is |R|/√(t_h t_g). In degree j>0 in one lane it is bounded by

    binom(m,j)/√(binom(t_h,j)binom(t_g,j)) ≤ (m/√(t_h t_g))ʲ.

Thus for total degree at least two across the lanes one can use m²/(t_h t_g). The expansion coefficients on the h side, in the normalized symmetric basis, depend only on t_h,s_h,e. The positions of the selected taps and the assignments of signs do not affect them.

For each matching degree vector apply 2ab≤a²+b² to the two scaled coefficients. In the sum over ordered pairs this charges the h side the squared coefficients times 1 in degree zero, |R|/t_h in degree one and m²/t_h² in the higher degrees. The other side is accounted for by the opposite ordered pair. This is a bound on the sum, without a separate claim of domination by the h side for each pair.

Now condition on t_h=t and s_h=s. We can average the multipliers independently of the squared coefficients just described. On a support the t effective signs at h are uniform with s negatives and the others are still independent. Each summand of R corresponds to an edge j→j+g−h modulo 128 on the support. Two distinct edges cannot be reversals since 1≤|g−h|≤7. In their product either a sign outside the t-set appears once, giving zero mean, or there are two or four distinct signs of that set to odd power. Negacyclic signs can be retained or discarded in absolute value. Define

    b(t,s)=max_{l=2,4} |∑_a (−1)ᵃ binom(s,a)binom(t−s,l−a)|/binom(t,l).

Then E R² ≤ E m + b(t,s) E m(m−1). Choose λ at least both √(E m+b E m(m−1))/t and E m²/t², clipping at 1 since both original multipliers are at most 1. These expectations over supports are conditional on t alone. Cauchy bounds the expected degree-one multiplier by the first expression. By Parseval the nonconstant squared coefficients sum to the variance. After averaging e the directed contribution is bounded by

    λ U(t,s)+(1−λ)V(t,s).

The diagonal h=g contributes U. Thus the total upper bound for the square after Jensen is the **average over the 56 ordered distinct pairs** of

    ((1+7λ) U(t,s)+7(1−λ) V(t,s))/8,

averaging t and s as well. Both coefficients are nonnegative, allowing the two rounded polynomial upper bounds even if their difference has no certified sign.

## Exact support counts

Use the colex pieces of [direction](../universal/direction.md) until the remaining free interval [0,n) has n<100. For width w=112 or 128 let the active tap positions at h be

    I={(8i+h−u) mod 128 : 128−w≤u<128}.

Function graph uses the edges starting in I with displacement g−h. An edge contributes to m exactly when both endpoints are occupied. In each piece omit edges with a forbidden endpoint. A forced endpoint costs nothing. Count each remaining edge by the numbers a,b of distinct optional endpoints in I and outside I. For ordered pairs of distinct edges first combine the two counts additively. The only possible shared endpoint is where one edge ends and the next starts. Subtract that endpoint once when optional, accounting for both orders. This gives the counts needed for m(m−1).

Let X,Y be the numbers of optional sites inside and outside I, f the forced count in I and l the optional taps to place. For a pattern requiring a,b optional sites, the number of completions with t active taps is

    binom(X−a,t−f−a) binom(Y−b,l−t+f−b).

Sum over pieces to get w_t, u_t, v_t, the total counts of supports, occupied edges and occupied ordered pairs respectively. Use u_t/w_t and v_t/w_t in the multiplier formula and round up to millionths. The remaining sign weight is binom(t,s)/2ᵗ. Function rates checks the total mass. The discarded partial colex piece is charged using Jensen over h directly with the maximum over t of the sign average of U. Restore the original v density and the first rank exception. The reported bound is the largest upward-rounded root over the sixteen i.
