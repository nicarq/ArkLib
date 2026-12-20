# Structured honest roots against the one-column L3 charge

The question is whether an admitted honest root can push the [one-column charge](../../directl3/marginal.md) past its limit of 1,492 ppm, or make the T2 image cells of one column dependent. No counterexample was found. No simulated history has a raw excess above 2 ppm once the opening is sampled. A class of roots does break the certificate, and so the proof as written. All numbers are measurements on single histories, five setups at most per root. None is a certificate.

## What was run

* **Roots.** [families.py](families.py) writes 26 root families as digit matrices. An admitted root is any full-field matrix. Its digit matrix holds the canonical balanced base-128 digits, four in $[-64,63]$ and a top digit in $[-8,8]$, with $|v|\le(q-1)/2$. The script checks this for every entry. The [native fold model](../../moving/history.hpp) accepts only **constant digit polynomials**, so every family is a root of constant ring elements.
* **Prefixes.** [run.sh](run.sh) builds $S_2$ and the 2,400 T2 image cells with [score/prefix.cpp](../../score/prefix.cpp), then the eight certificate tools of [check-prices.sh](../../directl3/check-prices.sh). Seed 0 is the reference setup, masks and point. Seeds 1 to 4 come from [moving/root.py](../../moving/root.py). The harness asserts that the first L0 and L1 proposals fit their digit ranges, which are the pass intervals. Every run passed.
* **Charge.** [charge.py](charge.py) repeats `certificates` and `debit` of [direct.py](../../directl3/direct.py) and [marginal.py](../../directl3/marginal.py). It records a failed input instead of asserting. A failed column is charged the smaller of the full price and the [top-31 bound](../../blockcover/budget.md#a-deterministic-alternative-before-l2-selection). On the saved prefixes it reproduces the charges of [marginal.log](../../directl3/marginal.log), 1,358.9, 1,375.8 and 1,349.3 ppm.
* **Truth.** [sim.py](sim.py) samples 4,000 raw L2 proposals as [fluctuation.py](../fluctuation.py) does, for all 512 columns. It prices the column energy with the directl3 table and allowances. This estimates the raw expected excess at that history. The opening enters as the archive's charge ("cap") or with uniform digits on point-dependent coordinates ("sampled").

## Results

| Root family | Histories | Failed columns | Charge, ppm | Sim. raw excess, cap / sampled, ppm |
|---|---:|---:|---:|---:|
| dense: equal value 1, 8, all digits 1, extreme digits, multiples of 4 and 8, sparse value 1 at 1/10/50%, identical, proportional, rank 2, uniform | 30 | 0 | 1,337–1,423 | 0.0–2.0 / 0.0–2.0, 3 simulated |
| zero | 1 | 512 | 0 (top-31) | 0 / 0 |
| one nonzero row (value 1, uniform, all digits 1) | 7 | 512 | $2.13\cdot10^8$ | 903–2,885 / 0.0–0.4 |
| one nonzero column, all rows | 5 | 512 | $2.12\cdot10^8$ | 0 / 0 |
| eight nonzero rows (uniform, extreme) | 2 | 512 | $2.14\cdot10^8$ | 0.4–153 / 0.0–0.4 |
| one class of S1 rows mod 4 zeroed | 7 | 320–454 | $1.28$–$1.90\cdot10^8$ | 0.0–0.1 / 0.0–0.1 |
| scatter6, scatter56 of [moving/root.py](../../moving/root.py) | 2 | 512 | $2.07$–$2.14\cdot10^8$ | 0.0 / 0.0 |

Per-band centres, widths, parity minima, second-harmonic sums and moments are in [charge.log](charge.log). For dense roots the band means of $u_j$ are 24,898, 25,123, 20,308 and 20,081, and the widths are 1,408 and 1,290. These match the six saved prefixes. The dense charges vary by about 80 ppm across seeds of one root, as much as across roots.

## Findings

1. **Dense roots stay below the limit.** All certificate inputs pass in 30 histories. The largest charge is 1,423 ppm. Multiples of 4 or 8, equal entries, low rank and extreme digits do not move it outside the seed-to-seed spread.
2. **Sparse L1 responses break the certificate under every setup.** One nonzero root row, eight rows, one nonzero column, the two scatter roots and a zeroed residue class of S1 rows fail in 320 to 512 columns at every seed. The most common failure is the second-harmonic sum $t\le16U=1.6\cdot10^{10}$, with band maxima from $2\cdot10^{11}$ to $7\cdot10^{12}$. The width, the second moment and the parity count follow. The top-31 fallback gives about 213 price units per column, because the T1 digit cells are dense. So the one-column reduction proves nothing for these roots.
3. **Their actual energies are benign.** The simulated low energy is 9,632 ± 561 with column means at most 9,670, as for generic cells. The middle energy is 8,705 to 9,580, at or below generic. The one-draw rejection estimate is 0.07 to 0.21. With a sampled opening the raw excess is at most 0.4 ppm.
4. **The opening cap is a second gap.** For single-row roots the basis finder labels 16 coordinates of block 12 as pivots and 99 as non-pivots. The [archive charge](../../excess/argument.md#charges-before-the-point) prices each non-pivot at the digit-square maximum 64. With exact response energies this alone gives 903 to 2,885 ppm at single-row histories. A perfect moment certificate would still miss the limit for these roots under the present opening charge.
5. **Image cells in a column are not dependent at any reached history.** [dependence.py](dependence.py) finds correlations of cells 512 apart of absolute value at most 0.045 and a variance ratio of 0.88 to 1.12 for dense roots, where comonotone cells give 5. Sparse roots have whole zero blocks and give ratios 0.13 to 0.56. This pools columns of one history and is no statement about the law.
6. **The filler pattern does not occur.** [structure.py](structure.py) finds at least 14 dense generic cells in every pair for every nonzero root. All-even cells number at most five per pair. No pair has an even cell with fewer than four generic cells, the count that restores generic energy in [filler.py](../filler.py). The generic cells come from the T1 digits, at least 15 per pair for one row, or from the L1 response, 16 per pair for a zeroed class. Inferred: a constant-digit row makes the L1 response sparse because the L0 and L1 masks have strides 32 and 16, so products stay on a stride-16 lattice.

## What this means for the proof

The target $D\le.001492$ for every admitted root needs a second branch. Sparse histories need a certificate that uses small middle energy and dense T1 images, not the second-harmonic attenuation. The opening needs a mean bound for non-pivot coordinates. A possible route, a guess, is to price the full column space of block 12 in the Fourier argument instead of capping it. Both failures happen with probability one for the roots above, so the [gated statistic](../../directl3/marginal.md#charging-only-the-remaining-histories) cannot absorb them.

## Not covered

* Non-constant digit polynomials. Supporting them needs `first` and `rootPartials` in [history.hpp](../../moving/history.hpp) and [points.hpp](../../moving/points.hpp) to take polynomial entries, a negacyclic product for T0 and the L0 response, and the partial evaluation over all 2,048 coefficients. [repeatBlocks](../../reference/profiles.cpp) covers rank one, two and eight with equal positions only.
* Probabilities over histories. Each root has one to five histories. The [variance inputs](../../variance/README.md) fix their own prefixes. Their sparse scatter roots are rebuilt here from `placement` as scatter6 and scatter56. The other eleven need their own root files.
* Selection after L0 and L1 rejection, and any later fold.

## Reproduction

From the research root, with a directory staged by [reconstruct.sh](../../slices/reconstruct.sh) and [check-prices.sh](../../directl3/check-prices.sh):

```sh
bash columnlaw/roots/replay.sh STAGED WORK PYTHON_WITH_NUMPY
```

This builds 54 prefixes in about 20 minutes on 12 cores and rewrites [charge.log](charge.log), [sim.log](sim.log), [dependence.log](dependence.log) and [structure.log](structure.log). The IACR library returned no paper on witness-dependent digit laws for sparse inputs in two queries.
