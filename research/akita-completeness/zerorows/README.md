# L3 with zero early products

The [full-rank example](../maskrank/README.md#a-full-rank-input-missed-by-the-test) that always misses the old early rank test now has a **0.8966%** upper bound on reaching L3 and exhausting its 4,096 coefficient proposals. A [larger family](ranks.md#a-family-of-fixed-tables) allows ranks 1,003 through 1,024, repeated setup images and 598 columns with arbitrary admissible entries subject to the specified row equalities. Its bound is **0.9410%** for each fixed input.

These are joint probabilities in the [ideal shared setup experiment](../overlap/argument.md#statement-and-scope), for any fixed allowed ordinary query. The analysis keeps the original [73,231-byte fp32 schedule](../refs/schedule-catalog.tsv#L94). It changes no setup, witness, nonce rule, proof or verifier. The bounds do not estimate total failure, the conditional failure probability after reaching L3, or the behavior of a particular seeded implementation. Arbitrary roots and transport through the successful L3 draw to L4 remain open.

The [more general test](ranks.md#a-broader-sufficient-test) allows arbitrary dependencies among 22 exterior rows as long as the 1,002 interior rows are independent modulo their span in both factors. It leaves 1,207 columns outside its early slot constraints. The other rank, tail, activity and admission requirements still apply.

## Why the example works

The earlier argument asked 16 zero rows to be independent. The new [repair proof](ranks.md) tests rank only on the columns involved in correcting a setup output. Three of the four compression bands suffice. It deals separately with the ordinary opening that shares a block with an image.

Fewer images remain for the middle digit calculation. A [distance test on the L1 masks](mixing.md#a-distance-test-on-the-actual-masks) shows that selected low cells of the previous response are close to uniform on their exact digit grid. This works even though the same setup produces both the response and the images. Relying on the images alone in the new estimate gives 2.4021%. Using the earlier response brings that estimate below 1%. The two numbers compare proof methods for the same experiment.

## Accounting for a shared proposal

Use the [earlier low, middle and high decomposition](../shiftprice/joint.md#the-raw-high-contribution). In column $j$ put $r=171(j-1)\bmod512$ and $h=171(j-2)\bmod512$. The [middle bounds](mixing.md#combining-two-single-sides) apply at $r$. At $h$ write $Z$ for the centered raw quadratic form with scale $3/126976$ and $d$ for the [trace excess](../shiftprice/earlier.md#splitting-the-high-pair). Use mixed norms $\|V\|_{i,p}=\|(\mathbb E_2|V|^i)^{1/i}\|_p$ over a fresh L2 attempt and earlier histories respectively.

At $h$ there are $28-\mathbf1_{h<448}$ T1 cells. Let $w=0$ for the family. For the original example take $w=7$ because at least seven cells always have zero input row. The [reverse scan](controls.log) finds seven at 128 positions and nine at 384. A zero row contributes no energy or spectral norm.

Use [the spectrum estimates](../pairenergy/spectrum.md#uniform-images-in-small-groups) on the sixteen selected T1 cells in two groups of twelve and four. Price every other nonzero T1 cell separately. Before extra observations such a single row has a unit entry by shortness, so its product is uniform. The [front and opening bounds](../shiftprice/earlier.md#l1-middle-high-and-opening-squares) use eleven available L1 rows, and $c_h$ is the [fixed suffix cap](../pairenergy/spectrum.md#three-sets-in-the-physical-layout). Put
$$
\begin{aligned}
 G&=81700+29500+(12-\mathbf1_{h<448}-w)9735,\\
 U&=224\big[8(26+48+9)+(6+\mathbf1_{h<448})47\big]+c_h,\\
 z&=171(8U+G)/10^6,\\
 d_*&=1465\big[8\cdot224\cdot9+(28-w)175\big]/10^6.
\end{aligned}
$$
Then $\|Z\|_{2,8}\le z$, $\|Z\|_{4,8}\le2z$, $\|d\|_8\le d_*$. The deterministic high center stays at 1,070. The expression for $d_*$ drops only the positive excess terms of zero cells.

Write $m_i$ for the second-norm bound on $\mathbb E_2 M^i$. Unlike the earlier split over blocks, the middle comparison uses the whole proposal. For $X=M+Z+d$ use $\mathbb E_2 Z=0$ and the triangle inequality in the two norms. This gives
$$
 \|\mathbb E_2 X\|_2\le m_1+d_*,\qquad
 \|\mathbb E_2 X^2\|_2\le (\sqrt{m_2}+z+d_*)^2,\qquad
 \|\mathbb E_2 X^4\|_2\le (m_4^{1/4}+2z+d_*)^4.
$$
The second estimate uses monotonicity of the outer norm on a subprobability measure. These inequalities retain all correlations.

Insert the three bounds in the [low-character cancellation and opening calculation](../shiftprice/joint.md#low-digit-cancellation-with-the-raw-term-present). That calculation uses **at most six pure late rows** at a time and the old uniform coefficient ceilings. Its low-character terms therefore require no independence with the newly used L1 response cells. Keep the [separate half prices](../partialrank/README.md#pricing-two-halves). The baseline is 512,338,400,688. The reciprocal fourth norm is below 1.057, and 181 parts per million cover the tail and reserves including the new rank and support exceptions. The [checker](price.py) applies these rounded ceilings after the [scalar price comparison](../shiftprice/joint.md#charging-an-exhausted-search).

| Input | Variable cost at 96 positions | Variable cost at 416 positions | Total with reserves |
|---|---:|---:|---:|
| Family | 2,004,402,281 | 7,223,918,499 | 9,409,320,780 |
| Original example | 1,913,250,417 | 6,871,170,109 | 8,965,420,525 |

The table uses parts per trillion and rounds up after summing exact rationals. A [separate calculation](controls.py) rounds the moment bounds, roots and costs to coarser integers and gets 0.9454% and 0.9014% respectively.

## Verification

Run `bash zerorows/replay.sh` in the research archive. It compares [19 supporting Lean declarations](ZeroRows.lean) and [their axioms](axioms.log), redoes the address enumeration, distance test, rank and price calculations, and runs the prior L3 replay with its 11,122,725 scalar checks. The [three examples](history.log) use the same setup tape and proposals with different input tables. The [reconstruction](physical.cpp) checks both projections, all 255 binary filters on the 43 masks and 3,024 low cells per example. The examples of ranks 1,016 and 1,003 activate all 598 optional columns, with eight and 21 repeated images respectively. The replay checks placement and arithmetic. The distribution argument and its connection to the schedule remain written proofs outside Lean.

## IACR Graphify

The [search record](graph.json) contains nine checked PDF hashes, queries, identifiers and page links on one snapshot. The following ideas informed the argument.

* [Security of Linear Secret Sharing Schemes with Noisy Side-Channel Leakage, discussion of Lemma 4](https://eprint.iacr.org/2025/987), [indexed page 5](http://192.168.1.112:8765/v1/papers/2025/987/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=5). Its connection between minimum weight and pointwise Fourier bias suggested counting active input phases for every nonzero output frequency.
* [Max Bias Analysis, Theorem 10](https://eprint.iacr.org/2025/503), [indexed page 19](http://192.168.1.112:8765/v1/papers/2025/503/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=19). Its largest-bias estimate suggested a multiplicative atom bound. Here the characters live on residues modulo 16. The power-of-two reduction and mask count are derived directly.
* [Locally Computable High Independence Hashing, Definition 4.1](https://eprint.iacr.org/2026/622), [indexed page 10](http://192.168.1.112:8765/v1/papers/2026/622/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=10). Rank after removing columns suggested testing only columns used in the correction.
* [Linear Distance for Fixed-Row-Weight Expand–Accumulate Codes, Lemma 8](https://eprint.iacr.org/2026/1753), [indexed page 13](http://192.168.1.112:8765/v1/papers/2026/1753/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=13). The fixed-support argument suggested counting each short binary filter first and taking a union at the end.

The estimates use the Akita colex support law and the actual placement of its digits. No external coding or leakage theorem is assumed.
