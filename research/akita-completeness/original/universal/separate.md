# L3 using two marginal laws

> **Column layout review.** The L3 inference using all three planes of one response pair in one column is withdrawn. [The address calculation](../columns.md) gives the corrected placement. The individual pair estimates and setup rank calculations can still be used with their own hypotheses.

Fix any request in the [original experiment](../Challenge.lean). This reduction permits the image and response to depend on the same setup even when revealing the entire source of the response would determine the image. It needs **two marginal comparisons**. Neither comparison needs to retain the readings used to justify the other one.

Let G be an event on the reached L3 histories. All comparisons below apply to the actual subprobability measure restricted to G, without renormalizing. One may discard some of its indicators separately in each upper bound. The conclusion concerns G only. The probability of missing G still has to be bounded, or covered using other estimates.

Use [the L3 column layout](../l3/tiles.md). Write Xⱼ for the packed image energy from nⱼ polynomials of T₂, Wⱼ for the **combined** two low planes on the two response cells j and j+512, Hⱼ for their high plane and oⱼ for the opening. On G require

    oⱼ+Hⱼ ≤ A for j<240,   Hⱼ ≤ B otherwise.

Add 224 on [80,272) to these allowances to obtain rⱼ. This covers any binary suffix there. Choose one row of the table before using the comparisons. The last two columns are upper bounds on the two contributions to the admission test.

| Group width g | A | B | μ | V | a | b | Image | Response |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 32 | 3000 | 400 | 9900 | 990000 | 20 | .7 | .239124 | .675122 |
| 64 | 5800 | 700 | 9900 | 990000 | 10 | .9 | .257935 | .698082 |
| 64 | 4800 | 500 | 10800 | 800000 | 10 | 1 | .257935 | .715703 |
| 64 | 5500 | 500 | 9900 | 990000 | 10 | .9 | .230709 | .698228 |
| 128 | 6200 | 800 | 9900 | 990000 | 8 | .9 | .150690 | .721599 |
| 128 | 5350 | 400 | 10800 | 800000 | 9 | 1 | .136220 | .777141 |

## Comparisons required

* **Image.** Partition the columns into groups of size g made of whole eight-column tiles. For each group separately require that its contributing image digits before packing have measure bounded above by 1.001 times the independent radix-16 grid. It suffices to have full field projection on the setup directions after revealing the multipliers used in **that group alone**, with any other observations needed to fix them. The field density is at most (2³²/(2³²−99))^(128·300). For consecutive groups with g=64 there are 6 to 8 distinct source rows and at most 40 image polynomials per group. At g=32 there are 5 or 6 rows and at most 20 polynomials.
* **Response.** Use the one-cell proxy of [the convex comparison](repeat.md) at μ,V and first-plane clip 6300. Let W* have the convolution of two copies with atoms rounded upwards as in [propagate.py](../l3/propagate.py). For the nonnegative increasing splines fⱼ defined below require

      E[1_G ∏ⱼ fⱼ(Wⱼ)] ≤ 1.01³ ∏ⱼ E fⱼ(W*).

  One sufficient condition is the independent donor grid on the entire set of response pairs, with the two separate cells in each pair using disjoint letters. Use the [eleven-mask bounds](../l3/earlier.md) in the first parameter regime, or the [five-mask moment tests](frequency.md) at the specified variance ceiling in the second. Apply the comparisons after dropping the image-law tests, including any rank indicators, and after paying the original selection factors. Earlier exceptional probabilities are separate. A comparison for one pair in isolation, or equalities of letters across different pairs on a periodic input, need additional work.

Write p₃ for the one-trial L3 admission probability. Under the stated conditions

    Pr[G and p₃<1/40] + E[1{G and p₃≥1/40}(1−p₃)⁴⁰⁹⁶] < 2⁻¹³⁹.

## Proof

Use the [upper-frequency calculation](../l3/spectrum.md). Its exceptional statistic R depends only on the image digits of a single tile. All other cells enter the pointwise estimate by their energy. Thus the image comparison covers this exception and the 512 image cutoffs of [tiles.py](../l3/tiles.py) at total price at most 1.001(2⁻¹⁴⁸+512·2⁻¹⁶⁰). Restrict the remainder to G′, the part of G passing all those tests. If p₃<1/40 there, the average of C(Xⱼ+Wⱼ+rⱼ) exceeds 39/40 for the increasing table C of [conditional.txt](../l3/conditional.txt), rounded up to the next multiple of 50.

For each column put i=⌈Xⱼ/50⌉. Choose a nonnegative array Lᵢ for this column as in [separate.py](separate.py). With i ranging only up to the rounded image cutoff, set

    Dⱼ(w) = maxᵢ (C(50i + 50⌈rⱼ/50⌉ + w) − Lᵢ).

This gives the pointwise upper bound Lᵢ+Dⱼ(Wⱼ). The choice of L uses an approximate logarithm of the bin masses. The proof works for any array because it checks the maximum and both expectations for the actual chosen integers.

For the image part put Mⱼ equal to the independent image-grid expectation of 2^(aLᵢ) times the indicator of its cutoff. Write H′ⱼ for an upper bound on log₂ Mⱼ. Apply Hölder with exponent 512/g to the product over groups, placing the indicator of G′ in every factor. After Hölder keep in each term only G and the cutoffs in that group. On its independent grid all the column digits are independent, including digits on different planes of the same field word. Hence

    E[1_G′ 2^((ag/512) Σⱼ Lᵢ)] ≤ 1.001 · 2^((g/512) Σⱼ H′ⱼ).

The image average can exceed 141/(ga)+Σ H′ⱼ/(512a) on mass at most 1.001·2⁻¹⁴¹.

For the response part use the continuously differentiable quadratic majorant construction of [earlier.md](../l3/earlier.md#propagating-the-prices-through-two-observations) on the increasing function 2^(b Dⱼ(w)). Its step is 50k with k specified per column class. The piece at relative position u∈[0,1] is y+d/2+du+cu². The updates y ← y+d and d ← d+2c give continuity of the function and derivative. Nonnegative successive maxima of the discretized second differences divided by two give nonnegative nondecreasing curvature. The checker verifies domination at each left endpoint of the required value at the right endpoint. This covers the full domain of W and the rounded proxy.

For this spline fⱼ let Jⱼ bound log₂ E fⱼ(W*). All grid powers use the upward dyadic bounds in propagate.py. A proposed upper logarithm p of y/x is verified by y·2^(m−p)≤x·2ᵐ with an integer m>p and upward rounding on the left. By the response comparison and Markov, the response average can exceed 141/(512b)+Σ Jⱼ/(512b) on mass at most 1.01³·2⁻¹⁴¹. The two prices sum to less than 39/40 in every row. Adding these two exceptions, the frequency and cutoff costs and (39/40)⁴⁰⁹⁶ proves the claim. No independence between the two averages is used.
