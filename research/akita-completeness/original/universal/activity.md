# A paired L4 price for the full scalar at slope 1.5

Use the honest experiment and positive comparison of [payphase.md](payphase.md) with its earlier checks. Fix any input, ordinary query and returned root proposal satisfying the **weak lift** of [suffix.md](suffix.md). At either sign σ=±1.5 on the full centered response statistic χ defined in [linearcombo.md](linearcombo.md), the average of the two branch log prices is at most **13.40**. This uses the retained V measure at the same separate price as before. There is no rank, activity or independence condition on the fixed early T₁ rows. The scalar estimate leaves the matrix obligations and the weak lift itself unresolved.

Run sixphase.py and activity.py with their dependencies. The former verifies three 22-entry phase tables by integer and rational bounds. The latter uses only these upper tables. Floating point chooses trial coefficients. Every upper inequality used in the result is rational. Use the earlier honest subprobability and the same exclusions, including [clipb.md](clipb.md). All activity choices below are made from the input, query and returned root mask before observing setup.

Write n for the number of nonzero prescribed X₁ rows among 0:65. Each has one T₁ product, a function of the first 256 big slots. For n≤20 use the ceilings at 20 and the low argument of payphase.md unchanged. For n≥21 leave the entire raw linear term on masks 16 through 22 of X₂ in the high factor, as in linearcombo.md. The five donor, C-mask and other D-mask allocations remain those of payphase.md. These seven early masks now all have their original law in every phase. Sparse inputs benefit from reduced high and projection costs. Dense inputs benefit from averaging the seven mask factors using only individual T₁ product marginals.

## The seven factors

In a phase class c=floor(k/16) mod 3 select N=336 positions. For c=0 omit one entire group of sixteen, uniformly among its 22 groups. For c=1,2 use every group. This implements the same Jensen inequality as sampling individual positions. Let t=K/(rN), with K from renyiphase.md at |σ|=1.5 and w=.40, r=.20. Expand exactly as in variablephase.md. At a product of the resulting characters take absolute values after averaging each independent mask. Keep, in addition to the old factors, the absolute characteristics of all seven early rows. They are functions only of the first 256 setup slots and the chosen frequency tuple. Thus the Y, opening and Z₁ integrations of variablephase.md still apply, holding those slots. Keep the whole frequency tuple in these extra factors, even the inactive positions.

Let Φ_b denote the conditional characteristic on row b of the complete monomial. The mask has symmetric law, so Φ_b is real. On the nonnegative sum and prior integral, use Hölder over b=16,…,22 with exponent seven. In each resulting factor replace |Φ_b|⁷ by |Φ_b|⁶=Φ_b⁶. This averaging is over the monomial choices as well as the setup. The bound on the log of the phase integral is the average of the seven individual log bounds.

At this last marginal use the V price from rawlinear.md. Its prefix comparison applies to any nonnegative function J of the first 256 setup slots with additive error ≤2⁻¹³⁰⁰ (E J²)^(1/2). Use J=Φ_b⁶≤1 on each monomial after releasing the earlier grids, before the regrouping below. Their original absolute weights sum to at most exp(K/r)<exp(120). This error and the single-product extension fee η²⁰⁴⁸<exp(.00005) below fit the increase from .07 to .071 in activity.py. This does not assert a uniform grid at fixed V.

## Regrouping the positive sum

For one extra row b fix the normalized donor mask tuple. Let m_k denote the old number of grid factors at k including the Z₁ contributions in variablephase.md. Use t=K/(rN), K from renyiphase.md at |σ|=1.5 and w=.40,r=.20. At active-set size j use the two old kernels a_j,b_j in renyiphase.py, raised to m_k at a singleton or other active position respectively. Write y,u for the inactive and active nonsingleton masses before this attenuation. The predesignation of cancellations in renyiphase.md gives

    y=1+.013 t²/2+.001 t⁴/24+exp(t)−1−t−t²/2−t³/6−t⁴/24,
    u=.987 t²/2+t³/6+.999 t⁴/24.

Every term still carries its conditional frequency law after stripping off the constant unit phases. In particular a singleton still has two equally likely orientations. The term j=0 is bounded by yᴺ. Group sizes j=1,…,336 into intervals [l,d] of length six. Replace both kernels by their respective maxima a,b' on that interval, on the nonnegative monomial sums. One upper bound drops Φ_b⁶ and applies the elementary symmetric mean inequality of variablephase.md with these common kernels. This is plain in sixphase.py.

For a second bound give each active position a factor z>0 and take out z raised to −d if z<1 and −l otherwise. Add all sizes outside [l,d], with the same kernels a,b'. This increases the upper bound because Φ_b⁶ is nonnegative at every setup and monomial. Now replicate the characteristic six times using v, the sum of six independent masks. At fixed v the sum of the terms factors across positions. Put

    h_k=y+z u (b')^(m_k),     s_k=z t a^(m_k).

After averaging orientations the singleton contribution is s_k Σ_i p_i cos(2π(C_v X₂[b,k])_i/256), with the site probabilities p_i of renyiphase.md independent of k and setup. Keep this contribution together with 1 when taking the modulus of the local sum. Since s_k≤1 by the trial check, the pair has nonnegative sum. All other terms can be bounded by their masses. This gives the expectation of the product of the following nonnegative factors over the common v and prior setup,

    h_k + s_k Σ_i p_i cos(2π(C_v X₂[b,k])_i/256).

Upward roundings of scalar coefficients and kernels are applied to the nonnegative monomial sums before forming this product. Increasing the coefficient of a negative cosine in this product alone would not be valid.

## Individual product marginals

Rows 16:23 of X₂ occupy physical positions [16384,23552). Subtracting the T₁ origin 15808 gives [576,7744), covering the second half of product 4, products 5 through 59 and the first half of product 60. Each row intersects nine products. At fixed v apply Hölder with exponent nine across these groups of positions, raising the entire nonnegative product in each group to that power. Each T₁ product is identically zero or uniform on its own marginal by [marginal.md](marginal.md). In the latter case extend to the independent digit grid at cost η²⁰⁴⁸. The cells in this group are now independent. After ninth roots the total density charge for the row is at most η²⁰⁴⁸.

If the product is identically zero the site costs h_k+s_k. Otherwise write P for packing, G=.993612 from renyiphase.md, and put

    H_i=G^(‖Pᵀ C_vᵀ e_i‖²),      H=Σ_i p_i H_i.

Every integer coordinate in this norm has magnitude at most 12. For 1≤j≤9 the modulus of the independent letter characteristic at j times such a coordinate is bounded by G to the square of the original coordinate, by abs_hat in laplace(). Apply Jensen over i on the ninth power and expand (h+s cos θ)⁹. Its Fourier coefficients are nonnegative with constant coefficient

    U(h,s)=Σ_{l=0,2,4,6,8} binom(9,l) h^(9−l) s^l binom(l,l/2)/2^l.

After grid averaging every other harmonic has modulus at most H_i. Thus the cell after ninth root costs at most

    g(h,s,H)=(U+((h+s)⁹−U)H)^(1/9).

No product marginal was used with another product held fixed. The same six masks remain shared across the whole row.

## Assignments and moments

Use the worst counts of variablephase.md. They apply to stratified class-0 omission because the numbers of extra available cells are constant on groups of 16. If a subset has larger m_k, first decrease them to the worst multiset after sorting, which increases the nonnegative monomial bound. For a fixed number of groups with nonzero underlying product, assign them to the largest m_k. Indeed the ninth power of g(h,s,H)/(h+s) equals H plus (1−H) times the mean of ((1+(s/h)cos θ)/(1+s/h))⁹. It decreases with s/h in [0,1]. The script checks the ordering of s/h at each trial. This assignment therefore increases the bound.

Use for any rational c>0 the tangent

    g(h,s,H) ≤ (8c⁹+U+((h+s)⁹−U)H)/(9c⁸).

Replace the product of the N upper bounds by the Nth power of their arithmetic mean, giving (J+K' H)ᴺ with nonnegative J,K'. In envelope() the coefficients are rounded up separately to mesh 10⁻¹⁵. The rational trial c is chosen near g(h,s,.22). A floating approximation chooses the z trial, after which the checker evaluates the full binomial moment through order N.

For j≥1 use Jensen to bound E H^j by Σ_i p_i E H_i^j. For each i, packing makes the norm in H_i a sum of squared signed occupancies after a signed permutation, with 32 weights one and 96 weights two. At a site hit in I of the six supports the conditional sign expectation at weight d is bounded by

    f_d(I)=2^(−I) Σ_l binom(I,l) y^(d(I−2l)²),    G^j≤y≤1.

There are exactly 186 hits. Factor out y^372 and expand f_d(I)/y^(2I) in binom(I,r), 0≤r≤6. The coefficients are the successive forward differences at zero. Replace negative coefficients by zero. The remaining expression has nonnegative multilinear coefficients in the six support indicators. By the inclusion bound of l3/shape.md applied independently to each support, bound the expectation of the product across sites by substituting .246 for each indicator. These site estimates raised to powers 32 and 96 and multiplied by y^372 give the first bound in laplace().

Alternatively enlarge the six signed masks to all supports at positive fugacity z. Use the site polynomial

    Σ_{I=0}^6 binom(6,I) z^I Σ_l binom(I,l) y^(d(I−2l)²).

Take its product over sites divided by 2^774 z^186. Indeed retaining just the admitted terms gives the required expectation with each signed mask of probability 2⁻¹²⁹. Both estimates are uniform in the signed permutation. Cap each moment by the preceding one since H_i≤1. Take the minimum of the two interval bounds, sum over intervals and take the log. The old variablephase.md price is available separately by dropping Φ_b⁶. This proves profiles in sixphase.py in thousandths of a nat, indexed by the number of groups of sixteen having nonzero underlying product in the selected extra row.

## From the profiles to the scalar log

For each phase class let D_c denote the number of its chosen groups across the seven rows having a structurally zero underlying product. Put h'=65−n. Each zero product has eight groups of 16. A product meeting just one row has at most three in class 0. At each of the six internal row boundaries a product covers local group indices 60,…,63 and 0,…,3 so has four in class 0. The two exterior halves have only two apiece. The checker enumerates these addresses. Hence

    D₀ ≤ 3h'+min(6,h'),      D₀+D₁+D₂ ≤ 8h'.

Write P_c(i) for the corresponding profile table and L_c(d)=max_i(P_c(i)−d(21−i)). By the seven-term Hölder step, the class price in thousandths is at most L_c(d)+d D_c/7. Use d=d₀ on class 0 and d=d₁ on both others, with 22d₀≥21d₁. For the weighted sum 22,21,21 it suffices to allocate 3h'+min(6,h') omissions to the first class and the balance 5h'−min(6,h') to the other two combined. This proves phase() including its minimizations. When n≤20 simply drop all these seven characteristics as in payphase.md. Then P_c(0) is valid, since at zero active groups the extra factor equals one and the same proof bounds the unmodified phase.

## Reduced high and projection prices

Here let n denote the true count or its upper bound 20 in the first range. Use the same rawcaps.md indicators and exclusions, with the following smaller parameters in their proofs. These are deterministic savings or replacements for existing bins, with unchanged required exception probabilities.

* Each zero row of X₁[0:65] gives a zero opening by Stock.openingEarly, as well as the zero T₁ product. In O subtract 32·14336=458752 from the energy cap and 45840000 from the squared operator cap of 3170 million per such row. The latter is at most 32·(7/4)·818745 per row by suffixcap.md. For the opening projection at most n+2 of the 67 nonscreened openings are active. In the weighted Jensen bound of payphase.md assign two the highest rate to and one the next-highest to15, with n−1 at to0. The lane average only sees the sum of these rates, since one may omit zero terms and use weights proportional to the retained rates. Interior openings stay at the old fee.
* Among T₁ products 5 through 64 at least max(0,60−n) vanish. In D subtract 687165 energy and 2·128·22500=5760000 squared operator cost per such product from generaltrace.md. They lie entirely in D and require no partial marginal. The early projected blocks of payphase.md in rows 16:23 have at most min(112,2n) active 64-cell blocks. When retaining the seven phase factors, charge the full td to those blocks. Otherwise use the old tde. The other early blocks and the ten partial late blocks are unchanged.
* In the high Z₁ bins of rawcaps.md use the smaller X₁ squared operator cap A=1750·10⁶+(n+1)·256·28·106260 by omitting the known zero rows. Keep its original weighted energy cap. For each k one may bound the prospective squared response by the minimum over trial 0<u<1 of

      .525 (k A +64·1250·10⁶ log(1/(1−u)))/u.

  This is the same Gaussian determinant chord applied at u/(.525A). Convert to the high-digit energy by the same hconst majorant. In hblocks() taking the smaller of this bound and the old one at each k is a deterministic choice before the draw. It uses one tail test per k. For the first successful bin k use the preceding bin failure bound exactly as in rawcaps.md, and pay only the final bin failure as an irreducible exclusion.
* In the Z₁ projection calculation of rawlinear.md retain all conditional bias and fluctuation bounds. The mask-to-raw term in the included part uses at most (16(n+1)+11)·256·2048·7/4 energy, since there are 44 raw rows and at most n+1 remaining rows per column. Thus replace .255 by T=.255(16n+27)/1067, and .600 by .345+T. On the omitted 12 columns replace .01028 by .01028(n+45)/110 for the same reason. These are the only changes in part and zprice. As before the doubled early-grid log moment is below 60, so the V weight can be retained throughout this marginal calculation.

Use the unchanged C,D Gaussian integrations, determinant bounds and two activity-independent bin ranges from payphase.md with the rates just obtained. For n≥21 the seven early masks are no longer tilted in the low integral. For the first 20 use the unmodified low allocation including its normalization. Trial penalties and bin fractions may depend on n since n is fixed before setup. The weights are w=.40 and r=.20 in both branches, with high weights .60 and .54 respectively. The first branch price is below 12.30 including the original fixed and opening charges. For the scalar cutoff of linearcombo.md use B=116. On setting the two low energy coefficients to zero the same harmonic and variance envelopes apply, and the phase expansion can still be padded to the identical K with the same site cap using opposite phases. Thus that cutoff proof, the signed allseed comparison and the positive constant-mode treatment still apply. The upper bound for the average follows at every prescribed input meeting the weak lift; there is no union charge over n or over the pattern of nonzero rows.
