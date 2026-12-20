# Exact characters, the uncapped opening and low-digit bounds modulo 4 and 8

Goal: a [one-column charge](../../directl3/marginal.md) at most 1,492 ppm on every staged history. [sparse.md](../sparse/sparse.md) reached 44 of 70. **This note reaches 60 of 70. It does not reach all of them.** Nothing in the protocol changes: sampler, setup reuse, challenge law, retry budgets, admission conditions and proof format are untouched.

Labels: **Lean-verified**, **written argument**, **computational certificate** (integer or outward-rounded arithmetic that a script reproduces), **numerical experiment** (sampling or a what-if, not a proof).

## Opening correction and interpretation of the table

1. **The original opening term has a sign.** The [earlier argument](../../score/digits.md#the-sign-of-the-opening-correction) gives $\mathbb E D^3\ge0$, $\mathbb E A\le0$ and $\mathbb E Z=0$. In [cubic.py](../../score/cubic.py), `raw[i][4]` bounds $\mathbb E(X+A+Z)$ from above. That suffices for $4\mathbb E(X+A+Z)\,\mathbb E D^3$ by [thirdCorrection](../../score/Prefix.lean). The [rational check](../../score/controls.py) covers all 3,200 nonempty projection counts. The initial review mistook this for a claim about the absolute mean. For shifted terms and the new opening tuple below, the sign argument alone would be insufficient. Section 5 uses a two-sided bound.
2. **This note, first version.** The *Ideal low digit* column was described as what any low-digit bound could reach. That is false where a cell of the pair is sparse: on 60 pairs of scatterEdge, single and right one cell is all zero and the true fourth root of $\mathbb EX^4$ is about 4,975, not 778 ([mod8.md](mod8.md)). The column is a what-if only. The three histories pass now, at 210 to 651 ppm, not at the 31 to 36 ppm the column shows.

## Result

| History group | Present | Threshold-free | New | Combined | Ideal low digit | Below 1,492 |
|---|---:|---:|---:|---:|---:|:--|
| 36 dense roots and saved prefixes | 1,335–1,423 | 1,333–1,419 | 1,333–1,420 | 1,333–1,419 | 1,333–1,419 | yes |
| column-one, 5 seeds | full price | 322–340 | 322–340 | 322–339 | 322–339 | yes |
| scatter56, staged twice | full price | 1,293 | 1,294 | 1,293 | 1,293 | yes |
| few-field | full price | 1,519 | 1,418 | 1,418 | 1,391 | yes |
| row-one, row-field, row-alldigits, 7 histories | full price | 8,829–12,265 | 1,132–1,306 | 1,132–1,306 | 947–1,080 | yes |
| fixed inputs dense, scatterRankOne | full price | 17,203–24,255 | 522–559 | 522–559 | 460–522 | yes |
| fixed inputs signed, zero | full price | 163,332–210,531 | 98–120 | 98–120 | 39–71 | yes |
| fixed input left | full price | 1.8 million | 1,391 | 1,391 | 35 | yes |
| zero root | full price | 9.7 million | 3.5 million | 0 by top-31 | 1 | yes |
| fixed inputs scatterEdge, single, right | full price | 1.9–2.9 million | 210 / 524 / 651 | 210 / 524 / 651 | 31–36 | yes |
| few-extreme | full price | 3,337 | 1,577 | 1,576 | 1,576 | **no** |
| classzero, 7 histories | 319.6–453.4 million | 1,784–2,397 | 1,638–2,080 | 1,638–2,079 | 1,638–1,945 | **no** |
| scatter6, staged twice | full price | 4,326 | 2,074 | 2,074 | 2,074 | **no** |

All values are means over the 512 columns in ppm of the price unit. Per history values are in [table.tsv](table.tsv).

* *Present* and *threshold-free* are [sparse/cert.py](../sparse/cert.py), unchanged.
* *New* is [charge.py](charge.py): per column the smaller of the harmonic route and the raw-middle route, with the three inputs of this note. **Computational certificate** resting on the written arguments below and on the archive's inequalities.
* *Combined* is the minimum of the three per column, and 0 for the zero root by the deterministic top-31 bound of [roots](../roots/README.md).
* *Ideal low digit* substitutes $3(420W_2)^2$ for the fourth-moment bound when that lowers the estimate. This diagnostic can understate the true moment for a sparse or empty cell, as [mod8.md](mod8.md) shows.
* *Sampled truth* is copied from [sparse/table.tsv](../sparse/table.tsv). **Numerical experiment.**

**Count: 60 of 70 entries are below 1,492 ppm; 10 are not.** The same 60 pass on the *new* column alone (with top-31 for the zero root). Repeated histories and synthetic inputs are included. The count measures test coverage, not a probability over honest roots. For each failing entry, the input that fails:

| Entries | Combined | Failing input | By how much |
|---|---:|---|---|
| scatter6, staged twice | 2,074 | Centred fourth moment of the first middle harmonic $A$ (section 2) | On the worst columns the fourth root is 1,800 to 2,300 after the shift. The measured centred value is 428 to 700. The low digit is already ideal there. |
| classzero, 7 histories | 1,638–2,079 | Same input, on the columns whose $\gamma$ is above 1,000 | Same size. An ideal low digit would lower the charge by at most 140 ppm. lowmod4 was run on classzero2 only, and lowmod8 on none of them. |
| few-extreme | 1,577 | No single input. The worst columns have a centre above 50,000 (typical 43,900) with width near 1,330 and a second-harmonic width of 224 to 252 (dense value 179) | 85 ppm above the target. The low digit is already ideal. |


## 1. The L2 support law and exact one-block characters

**Confirmed against the pinned sampler (written argument, reading [stream.rs](../../refs/stream.rs)).** The pinned schedule row [schedule-catalog.tsv line 94](../../refs/schedule-catalog.tsv) has `sec=Linf` at L2, so the sparse family has no operator-norm rejection. `SparseChallengeShell::validated` then sets the rank width to $\lfloor\log_2\binom{128}{31}\rfloor=98$ bits. `CandidateDecoder::candidate` reads 31 sign bits and a 98-bit rank, never rejects it, and calls `BinomialTable::unrank(rank,128,31)`. That loop picks, from the top element down, the largest $c$ below the previous element with $\binom ci\le$ rank. So the support is uniform on the 31-subsets of colex rank below $2^{98}$, and the 31 signs are independent fair bits. The filtered route (`sec=L2`) applies only at L4 and L5.

**Families (written argument).** Write $2^{98}=\sum_f\binom{n_f}{k_f}$ greedily with $k_f=31,30,\dots$ and $n_f$ the largest $n$ with $\binom n{k_f}$ at most the remainder. The ranks in the $f$-th interval are exactly the supports whose top $31-k_f$ elements are $T_f=\{n_g:g<f\}$ and whose other $k_f$ elements lie below $n_f$. Hence for any numbers $x_s$
$$
 \mathbb E\prod_{s\in S}x_s=2^{-98}\sum_f\ \prod_{t\in T_f}x_t\ e_{k_f}(x_0,\dots,x_{n_f-1}).
$$
There are 30 families, from $(126,31)$ to $(4,2)$. This is the archive's [30-layer decomposition](../../residue/argument.md#sampling-without-replacement), now as an exact formula.

**Checks (computational certificate, [colex_check.log](colex_check.log)).** [colex.py](colex.py) ports the `unrank` loop. On seven small laws every rank is unranked and the mean of $\prod x$ over all supports equals the formula in exact rationals (70 cases). At the production law the 30 intervals partition $[0,2^{98})$, 20,060 ranks including all interval ends unrank into their own family, and the inclusion probabilities sum to 31.

## 2. The mean of the first middle harmonic

**Written argument.** On the parity-$p$ grid $h(z)=2\operatorname{Re}(g_pe^{\mathrm i\theta z})$, $\theta=\pi/128$. Since $1_{z\ \rm even}=(1+(-1)^z)/2$, for every integer $z$
$$
 h(z)=\operatorname{Re}\big((g_0+g_1)e^{\mathrm i\theta z}\big)+\operatorname{Re}\big((g_0-g_1)e^{\mathrm i(\theta+\pi)z}\big).
$$
Blocks are independent and signs fair, so $\chi_i(t)=\mathbb Ee^{\mathrm itz_i}=\prod_b\mathbb E_{S_b}\prod_{s\in S_b}\cos(ta_{ibs})$ is real and
$\mathbb Eh(z_i)=\alpha\chi_i(\theta)+\alpha'\chi_i(\theta+\pi)$ with $\alpha=\operatorname{Re}(g_0+g_1)=-26.1043$ and $\alpha'=\operatorname{Re}(g_0-g_1)=.0039$. All $|a|\le16$, so $\cos(\theta a)>0$ and $|\cos((\theta+\pi)a)|=\cos(\theta a)$. Therefore $|\chi_i(\theta+\pi)|\le\chi_i(\theta)$ and
$$
 -\mathbb EA\ \ge\ (-\alpha-|\alpha'|)\sum_iw_i\chi_i(\theta)\ \ge\ \gamma\ \ge0 .
$$

**Why the certificate may subtract it.** The archive's [shift](../../harmonics/argument.md#moving-the-center) needs only a number $\gamma\ge0$ with $-\mathbb EA\ge\gamma$. Its inequalities $-\mathbb EA^3\ge844000\gamma$, $v_B=v_A+s^2-2s\gamma$ and $q_B=q_A+s^4-4s^3\gamma+6s^2v_A-4s\cdot844000\gamma$ for $B=A+s$, $s\ge0$, are the archive's written argument, with the scalar steps **Lean-verified** as `shiftSecond` and `shiftFourth` in [Harmonic.lean](../../harmonics/Harmonic.lean). The centre drops by $s$. Any $s\ge0$ is allowed, and [charge.py](charge.py) tries $s=\gamma f/8$ for $f=0,\dots,8$. The choice uses only the history and the column.

**Computational certificate ([harmonic_mean.py](harmonic_mean.py), [gamma.tsv](gamma.tsv)).** $\chi_i(\theta)$ is the formula of section 1 on cosines rounded down. All terms are positive, so the relative rounding error is below $2\cdot10^{-12}$, and $\gamma$ is floored after a $10^{-9}$ margin. Against 2,000 sampled proposals per history, the largest excess of $\gamma$ over the sampled $-\mathbb EA$ is 36 at a sampling error near 11 over about 35,000 pairs, which is noise. Medians agree to one unit (**numerical experiment**).

**What it does not give.** The shift removes the mean from the centre but not from the fourth moment: $q_B$ keeps about $2(\mathbb EA)^4$ because the inequality has no $(\mathbb EA)^3$ term. On the columns where $\gamma$ exceeds about 1,000 the fourth root of $q_B$ is 1,800 to 2,300, where the centred truth is 428 to 700.

## 3. The low-digit fourth moment with residues modulo 4

$X=\sum_iw_if(z_i)$ and $f=x^2-22+p$ on the parity-$p$ grid, with frequencies $\kappa=1,\dots,7$ as in [powers](../../powers/argument.md#fourth-moment-for-the-low-pair).

**A pairwise route does not exist (written argument).** The first-harmonic proof factors the four-row character through a pair function $F$ with $\sum_{6\text{ pairs}}F\le3\ell(x+y+z+w)$. For the low digit the phases live in $\mathbb Z/8$ and $\ell(v)=1-|\cos(\pi v/8)|$. Average the constraint over the tuples with $x+y+z+w\equiv0$: each pair is then uniform on $(\mathbb Z/8)^2$ and the right side is 0. So the uniform average of $F$ is at most 0, and no such $F$ gives decay on generic rows.

**The bound (written argument).** Expand $X^4$ over four slots (row, $\kappa$) at a fixed support. For each distinct row add its frequencies to $A_i$. Its class is 0, odd, 2 or 4 according to $A_i\bmod8\in\{0\},\{1,3,5,7\},\{2,6\},\{4\}$.

* If every class is 0 the character is constant on the grids. These tuples sum to the independent uniform value, at most $3(420W_2)^2$ (**Lean-verified** `uniformFourth`, [Powers.lean](../../powers/Powers.lean)).
* Otherwise the sign average is $\prod_{s\in S}\cos(\pi v_s/8)$ with $v_s=\sum_iA_ia_{is}$. Modulo 4, $v_s\equiv\sum_{\rm odd}\alpha_ia_{is}+2\sum_{\rm class\ 2}a_{is}$ with $\alpha_i=A_i\bmod4\in\{1,3\}$. Rows of class 4 or 0 do not enter. If $v_s$ is odd then $|\cos|\le\cos(\pi/8)\le1-.076$. If $v_s\equiv2\pmod4$ then $|\cos|=\cos(\pi/4)\le1-.292$. Let $h_1,h_2$ count these sites among all 3,840.
* Equation (1) of [powers](../../powers/argument.md#two-facts-about-the-colex-law) and its retained-loss count (scalar steps **Lean-verified**: [Layers.lean](../../residue/Layers.lean), `chord` and `retainedLoss` in Powers.lean) give, with $a$ the number of blocks having a coefficient not divisible by 4,
$$
 \mathbb E_S\prod_{s\in S}|\cos(\pi v_s/8)|\le B=\exp\big(-(245(76h_1+292h_2)-292\cdot765a)_+/10^6\big).
$$
  At most $2a$ counted sites lie in shifts 126–127 and $5a$ in 121–125, and each loses at most .292.
* $B$ depends on the tuple only through the rows of class odd or 2 and the residues $\alpha$. The coefficient mass of a row with $m$ slots and a given class is at most $\mu_m(\text{class})$, the larger of the two parity grids. By $\kappa\mapsto-\kappa$ the two values of $\alpha$ carry equal mass. A row with $m$ slots has weight $w^m\le2^{m-1}w$. Rows of class 0, and rows of class 4 next to a row of class odd or 2, are summed freely.
* If the nonzero classes are all 4, use the archive's $R_{d,292}$ unchanged.

Summing over the 15 set partitions of the four slots and all class assignments,
$$
 \mathbb EX^4\le3(420W_2)^2+\sum_{\text{partitions, classes}}\ \prod(\text{masses})\cdot\big(R(n_o,n_2)\ \text{ or }\ W^dR_{d,292}\big),
$$
where $R(n_o,n_2)$ sums $\prod w_i\cdot2^{-n_o}\sum_\alpha B$ over ordered tuples of distinct rows. A common translation of the rows moves sites and negates whole rows or whole sites. This permutes the patterns $\alpha$ and keeps $(h_1,h_2)$. So the sum over $\alpha$ is translation invariant and the archive's orbit representatives apply.

**Computational certificate.** [lowmod4.cpp](lowmod4.cpp) computes the 14 sums per pair in integers with the archive's upward exponential table ([mod4/](mod4)). [lowfourth.py](lowfourth.py) computes the masses and the partition sum. Two checks:

* With every $B=1$ the charged mass is $1.258\cdot10^{17}$, above the total mass $(W\sum|\hat c|)^4=1.2535\cdot10^{17}$. So no tuple is missed ([lowfourth.py](lowfourth.py) asserts this).
* [lowmod4_check.py](lowmod4_check.py) recomputes the one-row and two-row sums from the signed rows, over all ordered tuples and sign patterns, with no representatives and no bit planes. lowmod4 is never below the direct value ([lowmod4_check.log](lowmod4_check.log)). It is above by 0.3–5% in general, and by more where a pair at distance 128 dominates or a term sits at the table floor $10^{-12}$. The three-row and four-row sums are not cross-checked directly. They run through the same routine.

**How tight.** Fourth root of the bound by number of active blocks in the pair, over the histories in [mod4/](mod4). The ideal value is 778 and the sampled value is 734–744.

| Active blocks | Pairs | Modulo-4 bound, min | median | max | Archive bound, median |
|---:|---:|---:|---:|---:|---:|
| 2–3 | 370 | 2609 | 4123 | 7762 | 12627 |
| 4 | 633 | 1265 | 3734 | 7773 | 11256 |
| 5 | 477 | 1086 | 2398 | 7737 | 7846 |
| 6 | 509 | 818 | 1304 | 4645 | 6340 |
| 7 | 461 | 788 | 1188 | 4924 | 5775 |
| 8 | 397 | 779 | 1065 | 2803 | 5234 |
| 9 | 429 | 778 | 810 | 2324 | 4145 |
| 10–11 | 488 | 778 | 778 | 1328 | 3014 |
| 12–15 | 495 | 778 | 778 | 781 | 1922 |
| 16–30 | 1885 | 778 | 778 | 778 | 819 |

The bound is within a few percent of ideal from about 10 active blocks and loses below 8. It does **not** stay tight down to 5 blocks. The loss is the frequency-uniform step: at an odd site the bound uses .076 for every odd $v_s$, while $v_s\equiv\pm3\pmod 8$ loses .617. The archive's parity-only bound gives 978–9,252 on the same pairs.

### Residues modulo 8, and pairs with an all-zero cell

[mod8.md](mod8.md) resolves the residues modulo 8 (losses .076, .292, .617 and 1) and replaces the plain deduction by an average over each translation orbit (**written argument**; enumeration **computational certificate**, 8 to 14 seconds per pair). It was run on scatterEdge, single and right.

* Where neither cell is sparse it is tight from 3 active blocks: fourth root 778 to 808 on the 848 pairs whose sparser cell has at least 150 nonzero coefficients. The modulo-4 bound gave 805 to 3,068 there.
* Where a cell has 50 to 149 nonzero coefficients the bound is 781 to 2,280, 1.2 to 1.4 times the sampled truth, which is itself above 778.
* On the 60 pairs whose cell $r+512$ is all zero, $X=-4{,}928+Y$ with $Y$ the proxy of the other cell. A one-cell run gives $\|Y\|_4\le550$ and so $\|X\|_4\le5{,}479$, against a sampled 4,974 ([mod8.md section 8](mod8.md#8-pairs-with-an-all-zero-cell)).
* 36 pairs with 3 to 8 nonzero coefficients in a cell stay loose (5,064 to 7,477 against a truth of 873 to 1,680). They cost right 441 of its 651 ppm.

| History | Modulo 4 only | With modulo 8 | With the one-cell bound as well |
|---|---:|---:|---:|
| scatterEdge | 1,688 | 424 | 210 |
| single | 2,451 | 1,653 | 524 |
| right | 2,563 | 998 | 651 |

[charge.py](charge.py) takes per pair the smallest of the archive bound, the modulo-4 bound and these two. Each is valid and the choice uses only the history and the pair.

## 4. The opening cap

[opening.py](opening.py) centres every non-pivot coordinate at its exact digit mean in place of the cap 64. It bounds the second, third and fourth moments of the deviation through parallel classes of $\mathbb F_q$-linear forms, coplanar triples and rank-3 circuits. Its docstring holds the seven-step proof (**written argument**; the enumeration is a **computational certificate**, and `Psi2` uses a 16-term floating transform with a margin). The interrupted worker's draft was kept after an independent audit:

* every step was re-derived (multinomial counts 3, 12, 24; vanishing cases; each Cauchy–Schwarz pairing uses a jointly uniform pair) and compared with the code;
* [audit/toy.py](audit/toy.py) enumerates $\mathbb ED'^2,\mathbb ED'^3,\mathbb ED'^4$ exactly on toy fields with 3,204 coplanar triples and 23,175 circuits. The bound never fails, and it is attained on a case without planes ([audit/toy.log](audit/toy.log));
* [audit/pairs_indep.c](audit/pairs_indep.c) recomputes all 14 rows of [opening_pairs.tsv](opening_pairs.tsv) over all of $\mathbb F_q$ with a different digit routine. The output is byte-identical;
* [opening_check.log](opening_check.log) samples 2,000,000 points per history. Measured over certified is at most 1.006. The $z$-scores have mean −0.08 and deviation 1.08 over 80 columns, and a reseeded run does not repeat the largest (**numerical experiment**).

One sentence was added to step 6: the maximum over $\psi_r$ excludes $r=0$. Not re-proved here: the archive's character bound $9/q^4$ and the mass bound 1,200 of [excess](../../excess/argument.md). The sampler tests the uniform row-space law, so step 5 rests on the proof alone.

## 5. How the charge is assembled

For each column [charge.py](charge.py) takes the smallest buffered debit of [price.py](../sparse/price.py) over these offers. Each is fixed before the proposal and the point are drawn.

* **Harmonic route.** Centre $u+c-s$ with the parity rule of [sparse.md](../sparse/sparse.md#2-the-certificate-without-thresholds-proved-here). Width from the archive's mixed bound for $X+A+s$, with $q_X$ the smallest bound of section 3 available for the pair, joined to the high proxy. At $s=0$ the archived pair of [cubic.py](../../score/cubic.py) `fourth_joint` is also offered. Second harmonic split or not.
* **Raw-middle route** (archive choice "joint"). Centre `joint_u`, no remainder, and the fourth norm of the low proxy plus the raw middle and raw high proxies.
* **Point.** For $j<240$, either the archived opening pair $(c,n)$ or the tuple of section 4 with $\mathbb E(U+D)^4\le u^4+4u^3e_1+6vm_2+4m_0m_3+m_4$. On the raw-middle route $m_0$ is the archive's low mean bound $m_X$, since the raw proxies have mean zero. On the harmonic route $m_0=\min(\sqrt v,\ m_X+\max(\gamma_{\rm up}-s,\ s-\gamma))$. Here $\gamma_{\rm up}=\lceil1.0004(\gamma+1)\rceil\ge-\mathbb EA$ follows from the same sum with $-\alpha+|\alpha'|$ in place of $-\alpha-|\alpha'|$.

A minimum of valid offers is valid because the choice uses only the history and the column.

## What remains unproved

* The entries listed under the table.
* A low-digit fourth moment that is tight when a cell has fewer than 150 nonzero coefficients (section 3). No staged entry fails through it any more.
* The orbit averaging and the label symmetry of [mod8.md](mod8.md) are written arguments, not Lean proofs. Its three-row and four-row sums are checked on 240 random subsets, not on all.
* A centred fourth moment of the first middle harmonic (section 2). No route was found here. Exact four-row characters would cost about $10^{13}$ block evaluations per pair.

## Reproduction

Run `python3 -B charge.py --saved --ideal` here with NumPy and compare the output with [table.tsv](table.tsv). The compressed [snapshot](fixtures.json.xz) contains 512 column records and 240 opening tuples per entry, plus the indices checked for an empty second cell. Replaying the table assumes these inputs and the original numerical margins. It does not recompute all character sums or prove that the histories are reachable.

To regenerate the snapshot, use `python3 -B fixtures.py STAGED OUTPUT.json.xz` with a new output path. The generator reads the staged histories, matches the parity rows, checks the empty cells against the raw sources, and recomputes the opening tuples. `STAGED` holds `roots3/`, `fix/`, `stage13/` and `sparse/data`. The original calculations used the following commands with a NumPy interpreter `PY`.

```sh
PY -B colex_check.py > colex_check.log
PY -B harmonic_mean.py STAGED > gamma.tsv                          # about 25 minutes
c++ -O3 -march=native -std=c++17 -o lowmod4 lowmod4.cpp
(cd STAGED/stage13 && lowmod4 dense > mod4/dense.mod4)              # 2 to 80 minutes per history
PY -B lowfourth.py                                                  # masses and the coverage check
PY -B lowmod4_check.py ./lowmod4 STAGED/stage13 single 0 100 300 > lowmod4_check.log
c++ -O3 -march=native -std=c++17 -o lowmod8 lowmod8.cpp               # runs and checks: mod8.md
PY -B opening_check.py 2000000 STAGED/roots3:row-one_s0 ...  > opening_check.log
PY -B charge.py STAGED --ideal > table.tsv
```
