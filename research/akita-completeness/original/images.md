# Matrix images under adaptive observations of the same setup

Fix any admitted input and query. Use the coefficient experiment of [Challenge.lean](Challenge.lean), including the original first passing nonce. The following is a **joint** bound on reaching a level with excessive image energy after correcting for lost rank. It generalizes the [rank correction for L4](../fullrank/joint.md) to all four matrix-image segments. It does not assert full rank.

## What the bound pays for

Let T be the contribution of the previous matrix images to the packed energy of the source for the indicated level. For each field word i let Dᵢ be the sum of its balanced digit squares. The pack map weights 32 words per degree-128 polynomial by one and the other 96 by two. Sum-and-difference pairs are accounted for exactly. Thus T = Σ wᵢDᵢ. The quantities in the table are in physical energy units.

| Source | Previous images | Grid mean per word m | Full grid mean M | Bernstein limit | Sharper limit H | Remaining at ⌊S/31⌋ |
|---|---:|---:|---:|---:|---:|---:|
| L3 | 300 | 172 | 11,558,400 | 11,830,407 | 11,828,502 | range only |
| L4 | 96 | 514.5 | 11,063,808 | 11,595,063 | 11,587,041 | 13,446,062 |
| L5 | 56 | 1,709 | 21,437,696 | 22,927,577 | 22,894,820 | 24,114,320 |
| Terminal | 56 | 1,709 | 21,437,696 | 22,927,577 | 22,894,820 | 13,729,385 |

Let J be the omitted coordinates defined below. For every row of the table,

    C = Σ_{i∈J} wᵢ (Dᵢ − m)
    Pr[reached and T − C ≥ H] < 2⁻¹³⁸.

In particular for any of the three late levels the probability of reaching it with source energy exceeding ⌊S/31⌋ and the sum of C and **all other segments** no larger than the last column is below 2⁻¹³⁸. The statement does not condition on that sum. C can be negative. Replacing it by its positive part gives another valid test. One can bound it deterministically by the sum of the omitted weights times 340, 1,025.5 or 3,415, respectively. If many directions are lost, that version can cost more than the available margin.

## Adaptive exposure

Fix all points and proposal tables independently of the uniform 5,242,880-word setup. At each previous step expose only the setup-linear readouts needed to compute the next witness. The full list can be taken from [StockSource.lean](StockSource.lean) and [StockFold.lean](StockFold.lean).

1. The response, nonce decisions and opening are deterministic given the current state and fixed coins. If the previous search failed there is no event to charge. At all earlier steps expose the inner images and the necessary high products using the now fixed input and response.
2. After each decomposition expose the required outer and opening products, with coefficients fixed by that decomposition. For compression expose one layer at a time, forming the negative bits before the next linear measurement. Computed intermediate values are taken modulo the field when used in later field or digit operations.
3. Stop just before the target image readout. At that time its multiplier, its physical layout and whether the preceding response search passed are known. Later products, including compression of these target images, need not be exposed. If a quantity involves later values, retain the joint event until it has been upper-bounded by the image deviation alone.

This is an analysis order of the independent-coin experiment. In particular revealing the mask decision before the target readout works because the acceptance predicate is a function of the response and pool at this earlier state. The analysis does not require the prover to compute its messages in this order.

On a leaf that has positive mass every earlier decision is forced by the recorded responses to affine queries. Induction over the measurements leaves a uniform affine fiber u₀ + ker A. A repeated address is one variable throughout this induction. Write G for the current image map. Greedily choose its output functionals restricted to ker A in decreasing order of weight, breaking ties by index, retaining a functional precisely if it increases rank. Omit the rest into J. The retained outputs are independent uniform field words given the leaf, by surjectivity and equal fiber sizes. The weighted number omitted equals

    (128N − r(G)) + (96N − r(G₂)),
    r(B) = rank([A;B]) − rank(A),

where N is the number of image polynomials and G₂ comprises the weight-two outputs. Importantly,

    T − C − M = Σ_{i∉J} wᵢ (Dᵢ−m).

Thus only the retained outputs enter the probability estimate. The identity holds for any leaf and any degree of rank loss. No independent setup is supplied after any previous fold.

## Finite grid

A uniform field word embeds in a full grid of 2³² representatives at density ρ = 2³²/(2³²−99). For radix 16 the full eight digits are uniform and independent on [−8,7] using the asymmetric representative interval in [StockSource.representative](StockSource.lean). For radix 32 and 64 extend to [−2³¹,2³¹). The low six or five digits are uniform and independent. They encode a residue r modulo 2³⁰ in an interval inside (−2³⁰,2³⁰). For r ≥ 0 the four lifts have high digits −2,−1,0,1, and for r < 0 they have high digits −1,0,1,2. The squared high digit has the independent multiset law {0,1,1,4}. The total density cost on any leaf is at most ρ^(128N).

For centered weighted digit squares, let B bound the absolute value and V the sum of second moments over the full grid. Summing the small alphabets and using Σ w² = 416N gives the triples (B,V,H_B−M)

    (85,    377644800, 272007)
    (341,  1409571072, 531255)
    (1365,10883273856,1489881).

The independent-grid Bernstein step is checked in [image_grid](Bernstein.lean) using [OpenAI's finite Bernstein theorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Combinatorics/EditApproximation/Probability/BernsteinFinite.lean#L30). Removing terms only decreases the variance budget. At each indicated gap d, d² ≥ 96(2V+2Bd/3). Thus the tail is at most exp(−96) on the grid. The density loss still leaves it below 2⁻¹³⁸.

For the sharper limits use the full grid moment generating function for the uncentered total. By Jensen every omitted centered factor would have moment generating function ≥ 1. Reintroducing these factors is valid in the upper bound. If Φ(s) is the uniform average of exp(sx²) over a low digit and Ψ the corresponding average over the high digit (one for radix 16), use

    F(s)=Φ(s)^k Ψ(s),     k=8,6,5 respectively.
    F(s)^(32N) F(2s)^(96N) < exp(sH−96).

The tilts s in millionths are 709, 365, 131. [grid.py](grid.py) verifies this with upward-rounded products and exponentials and a downward-rounded right side. The checked losses are uniform on leaves, so averaging with the actual leaf probabilities completes the claim. The estimates neither divide by a reaching probability nor multiply by the retry count.

For L3 the image total alone does not imply simultaneous range bounds on the 512 columns. For later stages the uncharged response, opening, compression and rank correction must still fit together. The L5 range statistic is separate.
