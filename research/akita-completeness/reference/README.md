# How often does the L3 search exhaust its attempts?

[Mathematical argument](argument.md) · [Numerical results](results.tsv) · [Long searches](long.tsv) · [Without a rank test](holder.tsv) · [Verification](replay.log)

At the original **73,231 bytes**, the L3 coefficient check admits a conditional bound for both the actual compression outputs and the independent reference pair. This works by charging the largest possible energy of the two spans affected by B2. It avoids having to estimate a replacement error for rejection. The other first-success observables in [the comparison](../pivots/selection.md) still require their own proofs.

**The open question is how often expensive earlier histories occur for each honest root.** These results bound conditional costs or reached contributions in the [specified ideal model](argument.md#1-the-quantity). No sample frequency or full-protocol success rate follows. Nothing was added to the proof or changed in either implementation.

## A test that permits arbitrary root support and rank

Use any admissible exposure of the earlier setup. Each column $j$ has fixed squared energy $c_j$ after the compression allowance and removal of $n_j$ available packed cells. Even if some underlying rows are identical, the physical layout gives independence of the available images within each 16-column band. Different bands may be arbitrarily dependent. A fixed history can always use $n_j=0$ everywhere.

If $c_j+4816n_j\le H$ at every column, the following bounds hold for **no accepted proposal among the first 32**. They also upper-bound exhausting all 4,096. The number 4,816 is the mean energy of one packed cell under a dominating digit grid. The calculation uses the full distribution.

| $H$ | Upper probability |
|---:|---:|
| 35,000 | $2^{-132}$ |
| 40,000 | $2^{-64}$ |
| 42,500 | $2^{-35}$ |
| 45,000 | $2^{-8}$ |
| 46,000 | 1 |

[All ceilings](thresholds.tsv) use the worst counts in both halves of a band. The finer test in [report.py](report.py) uses each observed pair $(n_j,c_j)$. If $G$ denotes a test passed using only admissible observations and the cost there is at most $b$, then the unconditional reached cost is at most $\Pr(\mathrm{Reach}\cap G^c)+b\Pr(\mathrm{Reach}\cap G)$ under the stated reach assumptions. This separates the unresolved probability from the proved conditional cost.

## Full-length witnesses and setup reuse

Pairing slots $h$ and $h+440$ for $256\le h<640$ preserves all earlier products for [a family of periodic roots](argument.md#4-a-second-exposure-for-full-support) with up to 1,441,792 freely chosen field coefficients. The family allows full support. Varying only one slot would generally change earlier observations. After exposing each pair's sum, six entire A2 output rows retain independent uniform setup coordinates. The following three fixtures have all $2^{30}$ root entries nonzero and all 30 $S_2$ rows active. Their two projected minors each have rank 30. This permits integrating all 180 available images together.

All probability entries below are exponents $b$ meaning at most $2^{-b}$ for the indicated observation class. The first two columns need **no rank check**. The final column uses both checked minors. The inputs and the proof of the probability bounds are separate. Each example supplies a fixed class, and the integer calculations then integrate over the remaining random setup and masks.

| Full-length root | First 32, bands | All 4,096, bands | All 4,096, joint |
|---|---:|---:|---:|
| Constant one | 10 | 17 | 492 |
| Two alternating sign patterns | 11 | 19 | 592 |
| Eight repeated field-valued patterns | 10 | 18 | 447 |

The middle column uses the 128th-power bound. The [long-search table](long.tsv) also records lower powers. For instance the field-valued case admits 484 bits by using power 2,048 for a 4,096-attempt search. The 447-bit last-column entry evaluates the full power. The product majorant can worsen at larger powers even though the true exhaustion probability decreases.

## Other roots

The two methods below expose different information. The band method leaves more cells hidden. The corrected six-block windows allow the other images to be observed and supply joint uniformity on passing classes. The [window exception](../pivots/argument.md) is a separate probability over earlier observations. The band exponents below do not assume the joint-window event.

| Root | Images available to bands | First 32, bands | Images retained jointly | First 32, joint |
|---|---:|---:|---:|---:|
| Mixed signs | 142 | 192 | 26 | 196 |
| All six positions in each of six blocks | 154 | 130 | 26 | 133 |
| One coefficient in block 803 | 111 | 286 | 6 | 293 |
| Left support | 119 | 250 | 20 | 254 |
| Right support | 116 | 258 | 12 | 262 |
| Zero root partials | 125 | 241 | 21 | 241 |
| Six scattered blocks | 215 | 41 | — | — |
| 56 scattered blocks | 206 | 12 | — | — |

The last two use 56 signed entries at deterministic positions. The second scattered example gave a vacuous bound using columns separately. Handling 16 columns together gave 12 bits, and the [truncated product estimate](holder.tsv) gives 22 bits on the longer search. [The profiles](profiles.json) store every energy/count pair and a digest of each physical input.

## Energy at the first accepted proposal

For the largest six-block shape, take the joint-window test with 26 hidden images and require that the grid calculation for **13 consecutive rejections** is at most $2^{-52}$. Both the mixed-sign and dense profiles qualify, with upper bounds $2^{-79}$ and $2^{-54}$ respectively. This is an analysis cutoff. All 4,096 attempts remain scheduled.

On the intersection of reach, the passing window certificate and this exterior test, replacing the actual B2 outputs by an independent pair changes the **unnormalized** joint first and second moments of the normalized selected raw energy by less than $2^{-49}$ and $2^{-48}$. The score is zero on full exhaustion. See the [derivation](argument.md#7-transferring-the-selected-score), [exact calculations](transfer.tsv) and [Lean tail bound](Transfer.lean). The comparison averages on the original draw space. Dividing by the probability of a particular setup, observation or successful selection is not justified.

## Correction to the root response

The old replay used the root's input radix 128 for the folded response. The [opening parameters](../witness/input/fp32_dense.aks) and [predicate](../witness/input/fold_grind.rs#L453) require **six base-8 digits**. In particular a response coefficient 4 encodes as $-4,1,0,0,0,0$. The old model left it in the first slot. This changes later setup reads and energies. The [corrected six-block proof](../pivots/README.md) reserves all six digits, tightens the eligible pivot range and reduces the general joint count from 7–31 to **6–26**. The up-to-19 high outputs used in the B2 comparison are unchanged.

The old programs and their hash pins remain as historical records. [model.py](model.py) checks the frozen C++ and Python inputs, reads the actual schedule and assembles corrected temporary sources. The new physical replay, independent reconstruction and [window replay](../pivots/replay.sh) use this model. Earlier tables that assumed base 128 for the response cannot establish claims about this schedule. Use the [new seven-case calculation](recheck.tsv) for the aligned and mixed-sign histories. Other historical figures have no new certification here.

All seven corrected cases meet the second [95 ppm budget](../reach/README.md#1-charge-the-actual-l4-retry-probability), conditional on its remaining L4 and earlier hypotheses. This includes a bound on the conditional mean and average conditional variance of the last opening, which remains to be proved for the actual law. The second aligned case exceeded the earlier per-column cutoff. We replaced that cutoff by the [direct product test](cut.py). On the independent digit grid truncate each column after its upper tail falls below $2^{-42}$. Charge $512\cdot 2^{-42}$ once. For $r=0.019$, $m=2^{18}$ use
$$
 \Pr(\sum_j x_j>r)\le 2^{-33}+
 \frac{\prod_j\mathbb E[(1+x_j/15)^m\,{\bf1}_{\text{retained at }j}]}
      {(1+r/15)^m}.
$$
This follows from $1+\sum_jx_j/15\le\prod_j(1+x_j/15)$. The numerator rounds up and the denominator down. The grid bound is at most $2^{-32}$ on all seven profiles. The previous loss allowance covers the once-only change of measure by $1001/1000$. The seven observations do not estimate the probability that a root satisfies the assumptions.

## What the literature contributed

[Graphify search record](graph.json) includes the queries, returned paper IDs, frozen snapshot, claim identifiers and page links. We checked the source pages.

* [Pretzel, Lemma D.3, p. 62](https://eprint.iacr.org/2026/2970#page=62) separates a property of the exposed matrix from a uniform one-row failure bound. Here the analogous data are the observed costs and the locations of available image coordinates. Its numerical bound and sampling law do not apply to Akita.
* [PikkuFold, p. 26](https://eprint.iacr.org/2026/1809#page=26) uses moment comparison for an upper tail. A direct scalar comparison was too loose here. We kept the sharper [cubic-hinge calculation](../joint/admission.md), then took moments of the rejection cost over the hidden digits.
* [Tensor-train random projections, Lemma 3, p. 11](https://eprint.iacr.org/2026/2146#page=11) treats fixed-vector moments for a different random map. [The ORAM analysis, p. 24](https://eprint.iacr.org/2026/2321#page=24) exploits negative association. We have no such lemma for the folded witness, so the cross-band bounds allow arbitrary dependence.

## Reproduction

From the local fork with Lean 4.36.0, Mathlib packages, a little-endian C++17 compiler supporting 128-bit integers and Python 3.11 or later, run

~~~sh
cd research/akita-completeness
bash pivots/replay.sh --fetch
bash reference/replay.sh
bash reference/recheck.sh
~~~

The first command also checks the joint windows. For an offline run set AKITA_SOURCE_CACHE to the pinned source mirror and omit --fetch. The second verifies [17 Lean declarations](axioms.log), the independent minors, 11 histories, price and moment tables and negative controls. The third checks the seven earlier cases with corrected digits and repeats the mixed-sign lift checks. The [proof outline](argument.md) distinguishes the Lean results from schedule-specific mathematics and numerical checks.
