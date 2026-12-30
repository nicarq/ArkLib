# Removing the three unresolved shifts of the four-position sums

Work on the exact [L3 count prior](band_rows.md) for [(45)](mask_bands.md).
Write m for the minimum enabled count on D and zero elsewhere.
Use the earlier observations through X₂ including the tape and points,
so the direct offsets gⱼ (already rounded up in units of 50) are fixed.
For the fresh L₂ mask proposal retain only the **linear** observations

    Wₜ = Yₜ + Yₜ₊₁ + Yₜ₊₂ + Yₜ₊₃,              0 ≤ t ≤ 1020.

Y is the unrounded integer response, in vectors of length 128.
The same 30 masks act on the summed X₂ cells at every t. There is a
computable price P(W) below, including the case of no eligible products.
For every request, without a rank hypothesis,

    E m ≤ 2⁻¹⁴⁵ + E[1{P(W) > 499200000000} m].                    (69)

This uses the allowance of [mask_drift](mask_drift.md) **once**, with
the four new exceptional events inside it. One may keep its earlier
restrictions on the residual as well. Equation (69) removes the need
to control the distribution of the omitted carries given W on histories
passing the new price test. It does not require bounding a conditional
density of the response or even knowing its rank. The current gap is

    E[1{P(W) > 499200000000} m] < 127 / 2¹⁴⁵.                     (70)

A stronger, purely projected sufficient condition replaces m by 512·511
on earlier passes, dropping later restrictions. This loses information
about coverage and multiplicity. Use (70) when that loss is material.
Keep (33) separate. All probabilities are on the original submeasure.
No resampling, change of proposal order, L₂ passage conditioning or
change to first-passing selection and L₄–L₆ accounting is involved.

## What the windows determine

Let a = t mod 4. Starting with d₀ through d₃ zero, compute

    dₜ₊₄ = dₜ + Wₜ₊₁ − Wₜ = Yₜ₊₄ − Yₐ.

Two responses give the same W precisely when their difference is
four-periodic and the four offsets sum to zero, coordinate by
coordinate. The recurrence proves necessity and direct addition proves
sufficiency. The unknowns therefore comprise three free vectors before
applying any constraints from the masks. Allowing separate shifts for
the four classes below enlarges the feasible set.

### Every possible carry of the middle digit

Use w = (1,2,2,2) repeated 32 times and

    F(u) = (floor((u+136)/16) mod 16 − 8)².

On passage this is exactly the middle square at u, with all negative
endpoints included. The only unknown in F(Yₜᵢ) is a shift sₐᵢ = Yₐᵢ
modulo 256. It stays fixed across the class, including the second copy
at t+512. Partition 0,…,255 into K equal consecutive bins.
For t < 512 in class a set

    bₜᵢ(s) = F(dₜᵢ+s) + F(dₜ₊₅₁₂,ᵢ+s),
    Cⱼ = ∑ᵢ wᵢ max_s bₜᵢ(s),                 j = 3t+1 mod 512,
    Vᵢ(B,t) = wᵢ (max_{s in B} bₜᵢ(s) − 43).

The actual middle energy Mⱼ is at most Cⱼ. The maximum over a bin uses
**one** shift for the two contributions, including carries in both.
The centering constant 43 is twice the uniform digit second moment.
Any fixed centering works here. No uniformity of an actual digit is used.

Define

    G = ∑ₐ ∑ᵢ ∑ₖ max_{B,D} ∑_{t<512, t mod 4 = a} Vᵢ(B,t) Vₖ(D,t).

Then ∑ⱼ (Mⱼ−9632)₊² ≤ G. In fact choose the actual bin Bᵢ in a class.
The signed excess is at most ∑ᵢ Vᵢ(Bᵢ,t). Its positive part squared
is at most the square of this sum, including when it is negative.
Expand, sum over t, then maximize each inner product. Maximizing
individual signed products before summing t would lose the shared
shift. The [integer implementation](window_gram.cpp) uses the
unweighted rows, whose entries are in [−43,85]. Each dot product is
bounded in magnitude by 128·85², and the total by 512·224²·85².
The work for K bins is at most 4·8256·K² inner products of length 128.
This is per observed history. It gives no efficient enumeration of W.

### High energy from a conditional bound on the missing shifts

Write bars for uniform means over the indicated positions. The following
quantities are determined by W and X₂, respectively.

    zₜ = dₜ − mean_{t mod 4 = a} dₜ + (∑ₖ W₄ₖ)/1024,
    bᵣₐ = mean_{t mod 4 = a} xᵣₜ − mean_t xᵣₜ.

By linearity Yₜ = zₜ + δₐ with δₐ = ∑ᵣ maskᵣ * bᵣₐ. No high digit or
actual raw norm is needed to evaluate the test. Fix X₂ and use all
30 original masks before imposing passage. For each a form, using
ordinary inner products and the signed negacyclic shift S,

    cₖ = ∑ᵣ ⟨bᵣₐ, Sᵏ bᵣₐ⟩,   L = ∑_{k<128}|cₖ|,   τ = 128 c₀.
    Bₐ = ceil((2·.2625/.95) (170·.694 L + 1.5 τ)).

The matrix taking the concatenated mask to δₐ has output Gram matrix
with trace τ and absolute row sums L. Indeed each block is a signed
circulant, so the entries in a row are a signed permutation of c.
Consequently all eigenvalues lie in [0,L]. If L = 0 the contrast
vanishes identically. Otherwise use the original
[mask proxy and Gaussian integration](../l3/shape.md#the-quadratic-moment)
with exponent .95 ‖δₐ‖²/(2·.2625 L). Its log moment is bounded by
1.5 τ/L, by the chord of −log(1−.95x) on [0,1] and exp(3)>20.
Markov gives Pr[‖δₐ‖² > Bₐ] ≤ 2⁻¹⁷⁰ at **every** earlier observation
since exp(.694)>2. This conditional statement precedes observation of W.
Use a union over a, with no independence among the four contrasts.

For t < 512 let Q = ‖1024 zₜ‖²_w + ‖1024 zₜ₊₅₁₂‖²_w. Set

    r = ceil(√Q) + 2048 ceil(√Bₐ),
    Hⱼ = min(28672, floor((floor(r²/1024²)+448·27925)/42325)),
    j = 3t+2 mod 512.

Outside the contrast exceptions the weighted norm of the true pair is
at most r/1024 by the triangle inequality, using two copies and wᵢ ≤ 2.
Every passing letter y with high digit h has 42325 h² ≤ y² + 27925
by y−256h in [−136,119]. Summation proves the cap Hⱼ on its two
high cells. The three plane offsets are different permutations of the
512 columns. Combining their energies before applying these permutations
would give a different price.

## Combining the caps without another probability charge

Take the zero-credit load A from [mask_credit](mask_credit.md) with
the preselected eligible rows, using the deterministic cap in empty
groups. It depends only on earlier information. Keep all the credit
slots from mask_drift. Since the zero-credit cap dominates the
credited one, outside its earlier and low exceptions the paired low
energies lⱼ obey ∑ⱼ ((lⱼ−9856)₊/18816)² ≤ A/2. As in [(56)](joint_masks.md),
for u,v ≥ 0 use the saturated original direct tables Vⱼ and compute

    P = u A/2 + v G + ∑ⱼ max_{0 ≤ m ≤ Cⱼ, 0 ≤ l ≤ 28672}
        [ Vⱼ(gⱼ + ceil((Hⱼ+m)/50) + ceil(l/50))
           − u ((l−9856)₊/18816)² − v (m−9632)₊² ].

Only zero and the first integer at each ceiling change need evaluation.
Choose the best certified value among any tested K,u,v on the completed
observation. Every choice simultaneously bounds the true direct sum
outside the same exceptions, by substitution of the true m,l and
monotonicity. The price miss required on D is impossible if P ≤ T.
The exceptional contribution to m, including the new contrasts, is at
most

    512·511 (2⁻¹⁶⁷ + 54·2⁻¹⁶⁹ + 4·2⁻¹⁷⁰) < 2⁻¹⁴⁵.

This proves (69). This test can be weaker than evaluating (56) with the
true upper digits. Its gain is that the observation of the fresh masks
is linear. Replacing (70) by an expectation over arbitrary independent
windows would invalidate the argument.

## Reproduction and quantitative limitations

Run `python3 -B diagnostics/window_gram.py` from original. The
[checker](window_gram.py) regenerates the [rank-zero trace](residual.md#a-rank-zero-exposure-in-the-original-folds),
checks its two digests and uses Random(69) as in [joint_load](joint_load.md).
All 44 late rows have full activity and the first 60 early multipliers
are nonzero as checked through their products. Thus 1000 A = 17590.
The contrast ceilings are 93828, 96118, 93968 and 82912. The sum of
the high caps is 349625. The sum of the individual middle caps is
10250802. Fix u = 17000·10⁶, try integer v from 0 to 32, round the
price up once. The true direct sum is 75208853047.

| K | G | v | Upper price |
|---:|---:|---:|---:|
| 1 | 55347529676 | 0 | 987706273425 |
| 2 | 37589689503 | 10 | 834023495287 |
| 4 | 16760366581 | 12 | 603735611103 |
| 8 | 8379117536 | 20 | 483653351731 |
| 16 | 5687327074 | 25 | 422183228248 |
| 32 | 4906671442 | 26 | 402603879122 |

With v = 0 even the exact individual maxima give 987706273425.
At K = 32 and v = 26 the looser 1000 A = 28187 gives 492678379122,
still below T = 499200000000. No inference about the frequency of
misses follows from a single observation. The larger prices for coarse
bins only concern this bound and these rates.

The small check also enumerates 65536 configurations in radix four.
It takes two integer rows of length two with entries in [−2,1],
their sum modulo 16 as a third row, two shifts and their sum as
the third shift. The Gram bound holds on 256, 16640 and 48640
configurations of integer row rank zero, one and two respectively.
These ranks are features of the reduced experiment. The unrestricted
argument does not condition on them.

The [paper screen](carry_reading.md) motivated preserving shared carry
variables. The successful test maximizes over them after forming the
correlations. It leaves all setup probabilities intact. No field of
Retained.Estimates has been discharged.

## Formal boundary

The [Lean scope](WindowScope.lean.in) checks the four-window difference
and digit identities, reduction of both arguments modulo 256, and the
integer high inequality. For arbitrary finite arrays, `window_gram`
requires a single bin choice per letter and bounds on all pair inner
products. `window_price` requires the local affine majorants and
the two summed penalties. `window_debit` works on the actual History
given the earlier, 54 low and four contrast expectation bounds and the
pointwise debit. Its conclusion has the same allowance as
`credit_count` in [the earlier scope](MaskCreditScope.lean.in).
The stock instantiations, the subgaussian comparison and the finite
tables remain external arguments. In particular Lean has no premise-free
proof of (70).

The incremental check compared every prepared local input with the
previous audited build. It rebuilt OverflowLaw and EntropyLaw and
passed the frozen comparator controls with the target open. The
combined scope including the [support checks](window_support.md)
gave 123 dependency reports, with only propext,
Classical.choice and Quot.sound. The separate original-module sweep
found no sorry or nonstandard axioms on 2854 declarations in 125 modules.
