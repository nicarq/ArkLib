# A direct price for retries at L4

For the two L4 bounds of [RetryEstimates](../TierBudget.lean), remove **the moderate compression** from [onetrace.md](onetrace.md). Keep its rare compression and moderate square, with both coefficients chosen as there before the prospective tuple. The argument bounds the retry integral directly. It does not require a bound of 2⁻¹⁰⁸ for the entire moderate interval in TierEstimates.

Use arbitrary fixed inputs and an ordinary query on the original fp32 law and first-passing path. Write A for the common retained event. On reached paths require the same weak root lift, earlier comparisons and restrictions, either fixed-input alternative and 126 substitutions as in onetrace.md. Require the two remaining tests wherever that comparison uses the ordinary exterior. All exclusions charged in the calculation stay inside its budget. With pᵢ the score of [Challenge.lean](../Challenge.lean), set C=A∩{p₃≥1/40}, exactly beforeFourth. Then

    P(C ∩ {p₄<1/200}) < 2⁻¹³⁰,
    E[1_{C ∩ {p₄≥1/200}} (1−p₄)⁴⁰⁹⁶] < 2⁻¹³⁷.

The second left side is retryCost at 4 on lowerFourth, including the interval p₄≥1/40. Unreached paths have score one. There is no division by the mass of C. Neither the probability of missing A nor the remaining hypotheses on it are proved here. After the earlier checks run [shellbands.py](shellbands.py) and [retryfour.py](retryfour.py).

## Interpolating on the original law

Use the notation of [coherent.md](coherent.md) for the energy E of X₄, the energy Z of its first four rows, the high digits h, the orthogonal projection Π and e=25033103. Put

    W(μ)=(1−μ/256)(E−e)−μ(‖Πh‖²−Z/256).

For E≤28000000, each hypothesis p₄<ε implies E>e and W(μ)>0 at its indicated coefficient.

| ε | μ | d₀ | a | j | t | b | u |
|---|---|---|---|---|---|---|---|
| .005 | .454 | .2525 | 3.29023 | 2.7661 | .0023783 | 5.0655 | .1027 |
| .007 | .416 | .2386 | 3.23887 | 2.7585 | .0032797 | 5.0453 | .142 |
| .009 | .382 | .2248 | 3.19175 | 2.7521 | .0042574 | 5.1214 | .184 |
| .013 | .321 | .1974 | 3.10767 | 2.742 | .0065354 | 5.4705 | .283 |
| .025 | .176 | .115 | 2.909 | 2.72 | .0192 | 8.352 | .85 |

Use the proof of [shellcross.md](shellcross.md) with the displayed inputs to loss(). Use its first weight for the first four rows of this table and the second for the last row. In each case the checker proves a coefficient strictly above μ/(1−μ/256). Indeed the four-row Gram test there dominates 64‖Πh‖²−Z/4. When the latter is positive, multiply the resulting energy gap by 1−μ/256. Otherwise E>e suffices.

Let L=27300000. Delete the charged exceptional paths described below, with total cost O on C. On the remaining law restricted to C and E≤L, use the actual pricing steps j₀,j₁ attained by the two schedules below, including the opening region. These are pricing steps only, distinct from the detector indices. Define

    μ₀=.454,     μ₁=.176,     sᵢ=.9·10⁻⁶ jᵢ,
    X=exp(s₀ W(μ₀)),     Y=exp(s₁ W(μ₁)).

We will bound the integral of X on p₄<.013 by B₀<exp(−90.50), and that of Y on p₄<.025 by B₁<exp(−50.50). These are positive moments on the same measure. Write H for the separate bound on the remaining mass in C above L. For p₄<.005 the first implication gives X≥1, so the rare price is B₀+H+O.

Take consecutive thresholds l,ε in the table through ε=.013. On l≤p₄<ε put

    λ=(μ₀−μ)j₀/((μ₀−μ)j₀+(μ−μ₁)j₁),
    λ*=(μ₀−μ)95/((μ₀−μ)95+(μ−μ₁)40).

Then 0<λ≤λ*<1 since 40≤jᵢ≤95. The log of X^(1−λ)Y^λ is a positive multiple of W(μ) by affinity. Thus

    1 ≤ X^(1−λ)Y^λ ≤ X + X^(1−λ*)Y^λ*.

The second inequality uses the two endpoints in λ. Hölder at the fixed λ* bounds the mass by B₀+B₀^(1−λ*)B₁^λ*. No schedule partition is needed in this step. On [.013,.025) the mass is at most B₁. Multiply each interval price by exp(−4096l) for its lower endpoint l. Add (H+O)exp(−4096/200) and the bound 2⁻¹⁴⁹ for p₄≥.025 by [retry_price](../Exceptional.lean). This prices all of lowerFourth. The checker verifies both claimed bounds with rational upper estimates.

## The two restricted integrals

In [onetrace.md](onetrace.md) and [unmarked.md](unmarked.md), retain the actual path through the shell implication and the shift clips before dropping restrictions. The positive integrands after the initial exponential comparison there are precisely X or Y, with the appropriate threshold included. To bound the new moments, start with those integrands directly. Positivity allows the other restrictions on p₄ and E to be dropped after retaining the necessary clips. The opening and donor comparisons, the first-passing factor 40 on p₃≥1/40, the two low columns of [lastcolumn.md](lastcolumn.md) and the later signed scalar argument occur in the same order. The tests on earlier data are used only on the ordinary factor and are dropped before the signed comparison. In particular no later selection is imposed on a replaced marginal.

Write N=114688. For X use p₄<.013 and E≤L to retain

    ‖Πh‖² ≤ (L−e)/.321+L/256,
    ‖Πz°‖ ≤ 32‖Πh‖+30√N ≤ 288√N.

Here the 30 uses 16 for the residues and the already charged projection exception of [shellprice.md](shellprice.md) with 14 for the primary donors, simultaneously for the allowed assignments as in unmarked.md. For Y, and above L, use 542√N from passage as there. By the common-cell and coordinate formulas in shellprice.md the shifted raw response on each column has weighted absolute sum ≤224·660 and absolute coordinates ≤774, the latter even with the extra half in [rarecolumns.md](rarecolumns.md). The rounding variable J uses no extra half in its raw factor. In clips() the Gaussian tail at .065, the 400000 first-moment bound and the absolute polynomial estimate below 2²⁰ use the larger caps. In raw() and merged() of [primarychoice.py](primarychoice.py) use 660 for the rounding bound. Retain 625 in the **detector** rates, which are fixed numerical upper rates. The checker verifies t≤t₀ with the new pricing rates. The shift on the larger rare steps uses the same recalculation and comparison as rarecolumns.md. No label, hashing, image count or signed slope allowance changes.

For X use the schedules and both rare branches of onetrace.md, including the adjusted boundary 4.5. The rare argument there uses only the moderate square of the second profile. It needs no resolvent information on that profile.

For Y use the moderate detector schedule, slopes, low rates, widths and signed cuts of [singleopening.md](singleopening.md). In interval order the pricing steps are

    central     55 55 51 48 46 45 43 42 41 40 40 40
    negative    55 49 46
    auxiliary   55 51 48 46 45 43 42 41 40 40 40.

All these steps use the single ordinary price with the extra factor 1+exp(−30.91). In the ordinary mask factor write u for the ordinary power inside α=.99. Take f=√(270+45h*)/u for the tail flag h*. For M=R₁/u, the sole remaining moderate inequality gives ‖M‖_F≤f in complex coordinates. Thus at each available trial s=2σt with sf<1,

    M(I−sM)⁻¹ ≤ f/(1−sf) I.

Use this value on both U and Q. The angular cross coefficient K is zero as in the full operator estimate in onetrace.md. The determinant and count use the same square cap as before. This is geometry() in retryfour.py. The scalar feasibility calculation angular_test() of [maskpower.py](maskpower.py) has no matrix input. All trial prices actually used here take the displayed operator majorant.

Keep the original negative and auxiliary clips of [roleprice.md](roleprice.md), and the additional rare negative clip of onetrace.md. For central χ≥22 additionally retain

    ‖Qc‖² ≤ (110+30.86−3.6χ)/1.96.

Use the pure scalar bound at 3.6 from [sharedpoint.md](../universal/sharedpoint.md) and the independent prospective first six masks, at the same stage as the additional negative clip. For the pair (p,z) of [plainprice.py](plainprice.py) at zero-based index seven the new clip costs at most

    40 exp(z/2−2 log(1−2p·1.96)−110).

This is one signed scalar and one projection on the actual prospective tuple. The same 40 accounts for first-passing selection. At moderate vertices with upper contrast above 20 and no prior detached price, use the detached estimate with the central or auxiliary clip evaluated at the left endpoint. The checker verifies the central intervals used here start at or above 22. The clip holds on the original event, so it can be retained or dropped for each endpoint upper bound. As in [actualprice.md](actualprice.md) the extra diagonal price for the detached estimate is included. The negative price here keeps the earlier 111.8 clip.

## Charges

For E>L use the moderate calculation with exactly the reduced rates and low term of unmarked.md, at threshold L. Each summand at step j gains at least

    .9·10⁻⁶ j [431624+(1−μ₁)(L−26500000)].

This upper estimate H uses passage alone to clip the shift. All three integrals include the common log allowance .001+.01·.05+.11·.02. There are 41 pricing tuples including the reduced rates, and 22 detector tuples. Each count is below 256. For O take the exclusions of singleopening.md once, the extra 2⁻¹⁵⁰ of rarecolumns.md, and nine times the single clip charge displayed above, covering eight signs on the negative part and one on the central part. All are joint charges under the earlier assumptions, before any normalization. The last two numbers printed by retryfour.py are the resulting bounds in units of 2⁻¹³⁰ and 2⁻¹³⁷ respectively.
