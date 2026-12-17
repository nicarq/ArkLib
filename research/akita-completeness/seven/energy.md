# Energy proof and the six remaining rows

[Main statement](argument.md) · [numeric certificate](bounds.json) · [outward arithmetic](six.py)

**Correction, 16 December.** Use the [uniform row-8 seed test and revised cap](../zrows/energy.md) whenever row 8 is integrated before rows 6 and 7. The [recalculation](../zrows/repaired.json) supersedes the original numerical costs. The pre-candidate transfer is below $2^{-182}$. All reported final bit counts survive.

## Which quantities stay fixed

Use the [four-row observable replacements](../nine/argument.md) and [integration order](../nine/arithmetic.md). Test the old exceptions, the new [compensation](setup.md) and [rank](argument.md) failures, and new pair-seed tests on the original marginal of the comparison, before exponential weighting. As in the earlier argument, discard unrelated test indicators under each nonnegative integral. We never use the new rank conditional on the full collection of T2 observations.

S3 has 512 columns per row. The first six rows are exactly the $1024\cdot3=3072$ Z2 digit polynomials. The 240 E2 polynomials start row 6, followed by T2 in order $3312+8i+d$ for output $i$, plane $0\le d<8$. Thus row 6 ends with T2 indices 0–33 and row 7 is indices 34–97. Only these two rows change in the new last integration.

For each A3 pair keep its taps fixed. Perform the existing integrations over the reserved T9 sources, available low response factors, row 11, row 10 and row 8 in that order. When the old T2 digits vary, all of T2 indices 0–97 and S2 are retained. E2 is fixed by the earlier data and coins. The new row-6 and row-7 products stay fixed throughout. In the side partial comparison similarly integrate row 9 for the response, the suffix partial and both older side partials first. The separate partial-9 comparisons have no new factors. All old bounds are uniform in the necessary offsets.

For either kind of comparison now return to the marginal of just rows 6 and 7. Keep the reduced observations from the [setup proof](setup.md). Off the new exceptions, four independent raw T2 polynomials per row are available, jointly uniform across the two rows and conditional on all their other required inputs. One may compare their balanced digits to independent logical base-16 digits at density cost $(2^{32}/q)^{128\cdot8}<1.001$ by injectivity. The code permits two charges of 1.001 to cover the two rows. The remaining inputs and A3 taps stay fixed while the fresh digits vary.

### Images

For each row there are 4,096 fresh logical digits or 16,384 bits. With an independent fair digit string as reference, one nonzero packed difference is a unit by the same shortness argument as in [the image proof](../trio/images.md). Thus a uniform two-row seed has average absolute-sum error at most $2^{(8192-16384)/2}=2^{-4096}$ against two uniform images. Translation by other columns does not affect this distance. There are eight tests over four A3 pairs and two sources. Allow error $2^{-1500}$ each, outside uniform mass $8\cdot2^{-2596}$. Their use of the same seed is harmless since each good-seed bound is uniform in the translation and the input digit strings for the two sources are independent in the comparison. All seed exceptions are paid on the unconditional marginal. The A3 seed need not be uniform given the observation leaf.

### Partials

Use the [earlier Fourier recurrence](../images/partial.md). Each set of two adjacent fresh T2 indices gives an aligned 16-position face. Dividing the starting column by 16 gives the following high words.

| First A2 row | Row 6 faces | Row 7 faces | Row 8 | Row 10 |
|---:|---|---|---|---|
| 4 | 22, 27 | 0, 5 | 31 | 0, 1 |
| 6 | 23, 28 | 1, 6 | 31 | 0, 1 |
| 8 | 24, 29 | 2, 7 | 31 | 0, 1 |

Two 16-position faces in one source give a fifth mixing axis even when their high words differ in several bits. The ratio of their multilinear weights is a product of nonzero coordinate ratios and inverses. Fix all but one differing high coordinate. That ratio is uniform up to the usual $(Q-1)/(Q-2)$ cost, independently of the low four axes. This gives the same five-round bound as the contiguous 32-position face. A shared fixed high bit exists for each pair of words since none are complements. It supplies a scale for the earlier scalar test. No independence between endpoint tests is required.

At a regular endpoint let the three five-round strong tests be for 6, 7 and 10. On passing all three, use four strong side tests if row 8 also passes ($h=4$), and three otherwise ($h=3$, mass at most $2^{-60}$). Split these cases according to the existing [row-11 modes](../nine/arithmetic.md), taking the **minimum** of the two marginal probability bounds. If one of the five-round tests fails, use the scalar test on all three and charge both rows 8 and 11 at the maximum ($h=1$, mass at most $2^{-122}$). A scalar failure there is charged separately.

With exactly one degenerate axis choose by the axis and bit alone two surviving side rows with at least four effective axes ($h=2$, mass at most $18/Q<2^{-123}$). The [table check](geometry.json) enumerates all 18 cases for each choice of A2 pair. If the lost axis is a low bit, both two-face rows have three low axes and one high dilation, as does row 10. On loss of a high axis keep either a surviving 16-position face or both. A failed four-round test in the chosen rows costs at most twice the single test bound multiplied by $18/Q$. Charge all three other partials except P9 at the maximum. P9 always uses four disjoint 128-position faces. In the one-degeneracy case choose their two fixed coordinates outside the lost axis, leaving six active free axes. Their tests depend only on the endpoint. The reservation for the response still excludes all 128 positions per view.

The combined endpoint exception for reserved-face failures, weak scalar failures, two or more degeneracies and the failed surviving tests costs less than $2^{-178}$ including 1.009. It depends only on fresh ideal endpoint labels and the fixed placement. It is paid once directly, outside the setup likelihood transfer and before selecting an L3 candidate.

## Weights and arithmetic

Use the same centered grid moments $M_n$, capped pair factors $K_8,K_{11}$ and partial factors as in [the four-row calculation](../nine/arithmetic.md). The positive weights in percent are

| Class | Each of four A3 pairs $x$ | P9 total $y$ | Other partials $w$ | Controlled side partials |
|---:|---:|---:|---:|---|
| 4 | 18 | 8 | 20 | Four strong |
| 3 | 18 | 4 | 24 | Three strong |
| 2 | 20 | 8 | 12 | Two strong |
| 1 | 18 | 4 | 24 | Three scalar |

With $u=100t/x$, $J=M_2(u)+2^{-1500}e^{459648u}$, the image factor becomes
$$
 M_4(t)\,[J^{14} K_8(u)^4 K_{11}(u)^4]^{x/100}.
$$
Fourteen pairs comprise four each for rows 6, 7, 10 and the two remaining pairs of row 9. All together this counts $4+2(14+4+4)=48$ images. Partial 9 has tilt $100t/y$ and side partials have tilt $100t/w$ in their respective comparisons.

Apply [the same allocation to the response](../trio/argument.md#allocating-the-positions). One of four P9 views omits each position. In 256 positions one A3 pair also omits that position. The two available weights in percent are $a=100-y/4-x$ and $d=100-y/4$. The [recorded tilt index](bounds.json) gives $t=ai/10^8$. Use the [same two-tilt band tests](../trio/argument.md#a-common-challenge-band) with second index $\lceil ia/d\rceil$. The test choice depends on the endpoint class and predeclared placement, independently of the candidate. Each row records the band, raw tilt index, uniform exponential bits and ideal charged bits.

Use the [previous likelihood and selection calculation](../nine/arithmetic.md#selection-and-change-of-measure) on each term. The new uniform pre-candidate exceptions beyond the earlier allowance are bounded by $2^{-268}+16\cdot2^{-258}+8\cdot2^{-2596}$. Their sum with the earlier exceptions transfers to less than $2^{-183}$. The endpoint charge is separate. The 4,096 union or factor 26 on the histogram class concerns only the response candidates. This proves the two energy bounds.

## Remaining rows and the joint target

Let $V$ be the other 48 images and six partials of rows 0–5. At high plane $H\le1,300,000$ and binary charge $C\le49,152$, the selected cutoff leaves
$$
 24,950,000-1,300,000-49,152-17,480,000=6,120,848.
$$
A separate comparison against uniform outputs cannot work at this cutoff. In the independent full-grid model $V$ has mean $6,223,392$ and variance $792,883,728$. These use the top-square law $0,1,1,4$, the six independent low digits and per-ring sum of squared physical weights 416. Cantelli's inequality and subtraction of $54\cdot128\cdot99/2^{32}$ for excluded field lifts give [a lower bound](reference.json) of 92.9724% on exceeding this cutoff under independent uniform field outputs. This is a reference calculation only. It does not estimate actual prover failures.

Instead require the [weighted remaining-moment condition](../nine/eight.md#an-explicit-sufficient-condition) with $X$ from the six-row proof, $v_0=6,223,392$, $M_{54}$ and the [152 new band and endpoint combinations](bounds.json). In particular the left side uses $1_{\mathcal A} e^{tX+t(V-v_0)}$ and the right side uses $2^\ell M_{54}(ct)^{1/c}$ times the moment of $1_{\mathcal A}e^{tX}$. The following are separate **conditional** calculations. They also require the specified high-plane test, the [L4 correlation condition](../single/admission.md) $F_4\le20,500,000$, and the earlier sampler assumptions. Each includes the conservative additional allowances and retry term from the four-row calculation. With candidate factor 4,096 the result only covers selection followed by L4 exhaustion. With 26 it includes L3 exhaustion on the histogram class.

| Factor | High plane | $c$ | Allowance $2^\ell$ | Covered bits |
|---:|---:|---:|---:|---:|
| 26 | 1,300,000 | 1 | 1 | 150 |
| 26 | 1,200,000 | 1 | 1 | 171 |
| 26 | 1,200,000 | 1 | 2 | 170 |
| 26 | 1,100,000 | 2 | 1 | 173 |
| 26 | 1,100,000 | 2 | 64 | 172 |
| 4,096 | 1,100,000 | 2 | 1 | 171 |

The original 1,300,000 route misses the target with this estimate. The next problem is the dependence of the six Z2 rows. They are different positions and digit planes of a single response. For a fixed S2 they reuse all the L2 challenges. Any proof must preserve that dependence, pay for the exceptional histories and eventually address later folds. No new transcript bytes have been used.
