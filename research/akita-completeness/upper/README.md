# The high response digits can leave the L3 test

For each fixed admitted root and ordinary query, the [new argument](argument.md) replaces the **1,024 high response cells entering L3** by 512 upper bounds. The extra probability allowance for the whole selected L2 response is below $2.629\cdot10^{-9}$ in the ideal experiment. Each pair uses the same 930 signs as every other pair. The proof handles that dependence and the choice of the first passing response.

The [direct fp32 dense 30-variable schedule](../refs/schedule-catalog.tsv#L94) stays at **73,231 bytes**. The bounds are mathematical tools for the analysis. The prover sends no matrix, certificate or additional digit.

## What has been proved

Fix the physical input to L2. Before drawing signs, choose a bound on the weighted raw energy of each pair. Two options are available.

* The [matrix calculation](argument.md#a-finite-sign-bound) uses the actual supports. A positive matrix and a log determinant bound of 72 at the chosen scale give a charge of 998 per pair, except on the accounted event. A smaller charge uses the neighboring middle digits from the same response.
* The [52nd moment](argument.md#an-alternative-for-every-source-and-every-support) gives a bound from input energies for **every** support and rank. This option also works when the matrix calculation fails. Its charge can be too high to pass the L3 test.

With the [earlier hypotheses](../shifts/argument.md#experiment), let $J$ denote reaching L3 and $F$ denote exhausting its 4,096 coefficient attempts. The new sufficient test gives
$$
 \Pr[J\land F]\le
 \Pr[J\land\widehat V_{\rm mixed}>1080000000
       \land\widehat V_{\rm full}>150000000]
 +8.98953\cdot10^{-7}.
$$
**The first probability on the right is open.** The last term alone is below $2^{-20}$. The [remaining test](argument.md#what-remains-of-the-l3-test) needs only the two lowest digits of the response, hence its residue modulo 256. Its other inputs include the source, mask supports, eligible image rows and the shared setup. Those dependencies remain. The subsequent L4 distribution also remains open.

## Checks on saved histories

The [13 replays](results.tsv) share a mask tape. All 6,656 pairs met the matrix test. The largest certified log cost was 70.896722. These examples informed the choice of constants and give no estimate of how often a new history has large charges.

| Upper charge used in the mixed plan | Largest score | Histories below 1,080,000,000 |
|---|---:|---:|
| Previous score using observed high digits | 149,964,305 | 13/13 |
| Fixed 998 with the matrix test | 819,075,596 | 13/13 |
| Individual matrix bounds | 773,929,966 | 13/13 |
| Individual bounds and adjacent middle energy | 527,160,415 | 13/13 |
| Input energy alone for the raw bound, with adjacent middle energy | 367,559,844,391 | 8/13 |

The input-only raw bound sufficed for the 998 charge on 770 pairs regardless of mask supports. A [synthetic control](checks.md#a-failing-matrix-test) shows why the matrix test cannot be assumed from digit ranges alone. Its reachability through the earlier honest folds is unknown.

## Verification

Run `bash upper/replay.sh` from the research directory with the ArkLib package cache. The [replay log](replay.log) covers [28 Lean axiom checks](axioms.log), all 4,096 scalar digit triples, regeneration of the earlier inputs, and an [independent determinant calculation](checks.md#independent-verification) on the largest fee in each history.

[SignEnergy.lean](SignEnergy.lean) proves the sign bound. [LogBound.lean](LogBound.lean) supplies the certificate theorem given the triangular factor, rank-one corrections and rounding conditions. [Moment.lean](Moment.lean) proves the alternative for arbitrary row dependence. [UpperDigits.lean](UpperDigits.lean) checks the digit inequalities, weighting, union and selection arithmetic under their stated hypotheses. Instantiating those lemmas from the packed protocol, checking the generated matrices and combining the full experiment are written and executable checks. The complete protocol theorem remains unformalized. The [literature notes](checks.md#literature) identify the papers and their role.
