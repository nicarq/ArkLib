# The one-column L3 charge on sparse L2 witnesses

Goal: a [one-column charge](../../directl3/marginal.md) at most 1,492 ppm on every admitted root, including roots whose L2 witness $S_2$ is sparse. **This note does not reach it.** It locates every failing input, gives a certificate without the present thresholds that is proved for every $S_2$, and measures how far each remaining input is from the truth.

Labels: **proved here**, **exact computation**, **measured** (floating point or sampling, not a certificate), **inferred**, **guess**.

## Results

| History group | Present | Without thresholds | Sampled truth | Ideal fourth moment |
|---|---:|---:|---:|---:|
| 30 dense roots and the 6 saved prefixes | 1,335–1,423 | 1,333–1,419 | 0.0–2.0 | 162–172 |
| column-one, 5 seeds | full price | 322–340 | 0.0 | 29 |
| scatter56 | full price | 1,293 | 0.0 | |
| few-field | full price | 1,519 | 0.3 | 124 |
| classzero, 7 histories | full price on 320–454 columns | 1,784–2,397 | 0.0–0.1 | 144 |
| few-extreme | full price | 3,337 | 0.0 | 144 |
| scatter6 | full price | 4,326 | 0.0 | 56 |
| row-one, row-field, row-alldigits, 7 histories | full price | 8,829–12,265 | 0.0–0.4 | 47–51 |
| fixed inputs dense, scatterRankOne | full price | 17,203 and 24,255 | 0.0 | 6–7 |
| fixed inputs zero, signed | full price | 163,332 and 210,531 | 0.0 | 2–3 |
| fixed inputs left, right, single, scatterEdge | full price | 1.8–2.9 million | 0.0 | 2–3 |
| zero root | 0 by top-31 | 9.7 million | 0 | |

All values are means over the 512 columns in ppm of the price unit. Per history values are in [table.tsv](table.tsv).

* *Present* is [direct.py](../../directl3/direct.py) with [marginal.py](../../directl3/marginal.py). A failed input costs the full price. **Exact computation.**
* *Without thresholds* is defined below. **Proved here** from the archive's inequalities, **exact computation** in integers.
* *Sampled truth* is the raw expected excess $\mathbb E(C(E_j)/U-a_j)_+$ from [sim.log](../roots/sim.log) with a sampled opening, or from [sim2.log](sim2.log) with the exact opening law. **Measured.**
* *Ideal fourth moment* is the buffered debit at the sampled column mean, with the sampled fourth central norm as width and no remainder. It is what a fourth-moment certificate with exact centred moments would charge. **Measured.**

The combined charge $\min(\text{present},\text{without thresholds},\text{top-31})$ stays below 1,492 ppm on 44 of the 70 staged entries. These are the 36 dense histories, column-one, scatter56 and the zero root. **It exceeds 1,492 ppm on the other 26.** They are few-field, classzero, few-extreme, scatter6, the row roots and 9 of the 13 fixed inputs. scatter6 is staged twice, as a root and as a fixed input.

## 1. Why each input fails

The response spread explains every failure. The measured standard deviation of one response coefficient is 160–170 for dense roots, 120–135 for column-one, few-* and scatter56, 90–105 for row-* and scatter6, and 25–70 for the sparse fixed inputs ([mass.log](mass.log), **measured**). The first harmonic of the middle digit has period 256. Its character at one row is about $\exp(-(\pi\sigma/128)^2/2)$, which is $2\cdot10^{-4}$ at $\sigma=170$, .05 at 100 and .5 at 50 (**inferred**, Gaussian heuristic).

| Input and threshold | Inequality that fails | Loose or large |
|---|---|---|
| Parity minimum ≥ 500 | Only the sharper low centre needs it. The [fallback](../../directl3/argument.md#keeping-two-harmonics-of-the-carried-middle-digit) $9856+X$ always holds. | An artifact. It costs 224 of centre, and the 19 term is dropped. |
| Second harmonic $L\le .001$, $P_2\le16$ | $\mathbb EB^4\le44.4^2(3\cdot416^2+3\cdot832L+P_2^2)$ holds for all $L,P_2$. $P_2$ sums about $2\cdot10^5$ weighted row pairs of $\exp(-\sum\rho F/10^{12})$. The exponent is proportional to row mass. It falls from about 12 to about 4 when a third of the blocks are active. | Loose for row-one: the bound's fourth root is 549, measured 178. For the sparse fixed inputs B has a real mean. Measured fourth roots are 268–1,265. |
| $v\le31617$ | $\mathbb E R'^2\le v-18903$ holds for every $v$. | Tight for row-one: $v=31{,}644$ against a measured $\mathbb E(B+R')^2=29{,}760$. For the sparse fixed inputs $v$ is $9\cdot10^6$ to $4\cdot10^7$ against a measured $4\cdot10^4$ to $9\cdot10^5$. Higher modes have a real mean there. |
| Width $w+199$ | See the next three rows. | |
| Low fourth moment $q_X$ | $B_\lambda=\exp(-\lambda(245h-765a)_+/10^6)$ with $\lambda=.076$ per odd site. This is the worst case over the unrestricted even-frequency occurrences. With $a=5$–20 active blocks the exponent is 6–17. | **Loose.** The bound's fourth root is 978 (row-one), 1,216 (scatter6) and 5,000–9,250 (sparse fixed inputs). The measured value is 734–744 on every history. |
| First harmonic $q_A$ | $683^2(3(W_2/2)^2+3W_2L_1+P_1^2)$. $P_1^2$ is in effect $(\mathbb EA)^4$. | **Tight for the uncentred A**: bound 1,047, measured 910 for row-one. A is large because $\mathbb EA$ is between −480 (row-one) and −8,300 (single). Its centred fourth root is 428–700. |
| Mixed and cubic terms | $420W_2\,a$ uses the uncentred second moment of A. The triple distance test fails, which leaves Cauchy–Schwarz. | They inherit the mean of A and the loose $q_X$. |
| Opening cap | Every R coordinate is priced at the digit-square maximum 64 ([excess](../../excess/argument.md#charges-before-the-point)). | **Loose.** In row-one block 12 there are 16 pivots and 99 R coordinates in 67 parallel classes ([lambdas.log](lambdas.log), **exact computation**). Each R coordinate is a nonzero $\mathbb F_q$-linear form of the near-uniform pivot vector, so its digit is uniform up to $2^{-124}\cdot1200$ (**proved here**). The cap overcharges 42.5 per unit of weight. For row-one it alone gives 9,373 ppm in band 80–239 ([diag.log](diag.log)). |

[sim2.log](sim2.log) lists the measured moments next to the certified ones. The column fourth central root is 840–1,078 on every history, at or below the dense value (**measured**). The bounds are loose, and the true middle energy is lower, not higher.

## 2. The certificate without thresholds (proved here)

For each column take the smaller of two debits ([cert.py](cert.py), [price.py](price.py)).

* Use the centre $u+c-224$ if the parity test passes and $u+c$ otherwise. Add 19 to the width only on a pass.
* *Split.* Width $w+W_B$, with $W_B$ the fourth root of the second-harmonic bound at the actual $L,P_2$, or 2,985 if its matching minimum is negative. For the latter use $896c\le2985$ directly for each parity grid, checked in [parity_grid](../../directl3/spectral.py). The looser $448\sqrt{44.4}$ alone would require rounding up to 2,986. Remainder $\mathbb ER'^2\le v-18903$ and cap 4,710.
* *No split.* Width $w$, remainder $R$ with $\mathbb ER^2\le v$ and cap 7,520 ([argument](../../harmonics/argument.md#remainder)).
* Use the buffered debit of [columnlaw](../README.md) with $k\in\{1,\dots,20,22,25,28,32,40,50,64,100\}$ and 14 buffers. The penalty uses the cap of the chosen remainder. No centre or width clamp is applied. The price table reaches 142,500.

Each step is an inequality already in the archive, applied without its numeric threshold. A minimum of valid bounds is valid because the choice uses only $h$ and $j$. It is 3 to 6 ppm below [marginal.log](../../directl3/marginal.log) on the six saved prefixes and up to 23 ppm below the present charge on the dense roots. It never exceeds the present charge.

## 3. Design for a sparse branch, and what is missing

1. **Opening, proved here but not implemented.** Centre every P or R coordinate at 21.5. The deviation is $D'=\sum_{i\in P\cup R}w_i g(E_i)$ with $g=d^2-21.5$ centred exactly on $\mathbb F_q$. Group coordinates into parallel classes $c$ of linear forms with weights $W_c$. Under the uniform law, $\mathbb E D'^2\le\sigma_g^2\sum_cW_c^2$ with $\sigma_g^2=378.25$. Non-parallel pairs are independent, and parallel pairs follow from Cauchy–Schwarz. For four indices the Fourier relation space gives a bound per rank:
   * rank 1: $\mathbb Eg^4$;
   * rank 2: $\sigma_g^4$, by a pairing with bijective projections;
   * rank 3: $\max|\hat g|^2\sigma_g^2$ when the circuit has all coefficients nonzero, otherwise 0;
   * rank 4: 0.

   The cross term with the mask is bounded by $4\|U\|_2\sqrt{\mathbb ED'^2\,\mathbb ED'^4}$, since the sign of $\mathbb ED'^3$ is unknown. The missing piece is the enumeration of coplanar triples and rank-3 circuits among the classes. Row-one block 12 has about $2.5\cdot10^5$ triples among 67 classes, which is feasible.
2. **Centring the first harmonic, half done.** [shift.py](shift.py) applies the archive's shift inequality for any $s\ge0$. That inequality only needs $\mathbb EA\le-\gamma$. An exact $\gamma$ needs one-row characters $\prod_b\mathbb E_{S_b}\prod_{s\in S_b}\cos(\theta a_s)$, at $\theta=\pi/128$ and $\pi/128+\pi$, over the colex family decomposition. That is not implemented here. With the *sampled* $\gamma$ ([whatif.log](whatif.log), **measured**, not a certificate) the charge drops to about 8,700 (row-one), 2,990 (scatter6), 2,050 (classzero0), 3,090 (few-extreme) and 14,500 (fixed dense). The shift alone does not close any of them. The inequality lacks the $(\mathbb EA)^3$ part of $\mathbb EA^3$, so $q_B$ keeps about $2(\mathbb EA)^4$.
3. **Very sparse inputs.** The archive's raw middle option ($y^2\le az^2+b$ with trace moments) is valid for every $S_2$. It lowers the centre by 3,700–6,300 on left, right, single, scatterEdge, signed and zero ([inputs.py](inputs.py), field `joint_u`). Its middle fourth root is only 690–940. The width is still 6,200–10,100 because it includes $q_X$.
4. **Low digit, open.** The measured fourth root of X is generic everywhere. The bound needs a per-site loss beyond parity for configurations with unrestricted even-frequency rows. Splitting $X$ into its odd and even frequency parts removes those configurations. Minkowski then makes row-one worse, 1,216 against 978. The $d=4$ term still gives about 2,600 on left (**exact computation** on the `.par` values). **Guess:** a mod-8 enumeration of the odd aggregate together with the rows that carry even frequencies is needed, as in [triples.cpp](../../score/triples.cpp).
5. **Centred moment of the middle digit, open.** The archive's matching bounds are tight for $\mathbb EA^4$ but cannot subtract $(\mathbb EA)^4$. A centred bound needs per-block covariances of rotated rows summed over four-tuples. I found no proved route. The Efron–Stein, Burkholder and hypercontractive bounds I tried lose factors of 3 to 15 in width (**inferred**).

## What remains unproved

* Item 1 needs its enumeration and item 2 its exact characters. Both are finite computations whose inequalities are stated above.
* The low-digit fourth moment for fewer than about 25 active blocks and the centred middle fourth moment have no proof. Without them classzero, few-*, scatter6, the row roots and 9 fixed inputs stay above 1,492 ppm.
* The scale of the slack is measured: the dense certificate charges 1,355 ppm where the ideal fourth-moment value is 162.

## IACR graph

Two LAN graph queries on character sums of subset sums modulo powers of two and on digit fourth moments returned no bound for these sums. [Sonata: Certifying Canonical Openings in High-Arity Lattice Folding](https://eprint.iacr.org/2026/2011) may bear on item 1. It was not read.

## Reproduction

The staged prefixes are in the scratchpad `roots3/`, `fix/` and `stage13/`.

```sh
cd STAGED && python3 -B sparse/inputs.py sparse/data NAME...   # per-column archive inputs
python3 -B cert.py data NAME... > general.log                   # present and without thresholds
python3 -B diag.py data NAME...                                 # per-band breakdown
cd STAGED && PY sparse/sim2.py sparse/data 2000 NAME            # measured moments, truth, ideal4
PY whatif.py NAME                                               # sampled-gamma shift (measurement)
python3 -B lambdas.py STAGED NAME                               # opening linear structure
PY mass.py STAGED NAME...                                       # response spread
```

`PY` is a Python with numpy. All 70 histories take about 15 minutes on 14 cores.
