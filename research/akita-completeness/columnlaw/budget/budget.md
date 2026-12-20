# What the cells without a law may cost

Scope: the [one-column charge](../../directl3/marginal.md) with the [buffered price](../README.md), the seven column types of [uncovered.md, section 1](../images/uncovered.md#1-where-the-cells-of-one-column-come-from), and the six saved prefixes. Nothing here changes the protocol or the proof size. This note turns the limit on the mean charge into statements about the P and N cells of one column, and prices each statement.

Labels: **Proof** means a written proof in this note. **Measured** means a floating-point number from [budget.py](budget.py), stored in [budget.log](budget.log). It is a numerical experiment, not a certificate. **Guess** means what it says. The [Lean audit](lean/README.md) covers the three finite-law inequalities in section 2. Applying them requires the stated distribution assumptions and a convex, nondecreasing cost. The numerical tables and the assumptions on the actual cells remain outside the Lean proof.

## Errors and gaps found in archive files

1. **The buffered charge is not a convex function of the column energy.** [uncovered.md, section 4](../images/uncovered.md#4-digit-energy-on-a-coset) and [fixed.py](../fixed/fixed.py) call the comonotone coupling the worst case "for every convex cost". The charge curve of [coupling.py](../coupling.py) is not convex on its 50-step grid, and it is a step function between grid points. So the comonotone number is not yet a proved worst case for this charge. A convex cost that lies above the charge repairs this. It raises the independent mean by 16 ppm, from 1,364–1,391 to 1,380–1,408 (**measured**). Every worst-case line below is given for both costs.
2. **Two different things are called "comonotone".** The stop-loss table of uncovered.md couples an arbitrary cell with the rest of the column. [fixed.py](../fixed/fixed.py), variant `c_fixed_comonotone`, couples the cells without a law with each other only and keeps them independent of the cells with a law. The reported 1,480–1,488 ppm is the second kind. It is not a worst case unless the cells with a law keep their law given the others. Below these are models A and B.
3. **A cell without a law has no marginal either.** Both models give the arbitrary cell the reference marginal. For the 1,392 cells outside the 1,008 with a marginal law, this is an assumption, not a fact. With no statement at all, one such cell per column at its largest energy 14,336 gives a mean charge near 1.1 price units (**measured**).

The limits: [marginal.md](../../directl3/marginal.md) asks for $D_{\rm init}\le1{,}492$ ppm or $D_2\le1{,}498$ ppm for exhaustion, and 1,413 or 1,419 ppm for the .98 test. The charge priced here is the per-history charge before L2, so 1,498 and 1,419 are the natural limits. The tables give all four.

## Answers in brief

1. **"Every P and N cell arbitrary" never fits.** With arbitrary coupling to the rest (model A) the mean is 4,669–4,827 ppm. With the lawful cells independent of the arbitrary ones (model B) it is 2,409–2,486 ppm. At most 2.9% (A) or 9.2% (B) of the columns could be in that state under the 1,492 limit (**measured**).
2. **How many cells must get a law.** With one value of $k$ per column type, at least 1,424 of the 1,680 P and N cells need a law in model A, and at least 672 in model B, for the 1,492 limit on all six prefixes. For 1,413 the numbers are 1,616 and 1,008 (**measured**).
3. **Model B allows one arbitrary cell per column at no cost**, and two per column only against 1,498, with 1.6 ppm to spare on the worst prefix. Model A allows one arbitrary cell in about 40% of the columns.
4. **A law is not needed. A conditional order bound is enough.** If each cell, given the cells before it in some order, is no larger than a reference cell in increasing convex order, the column costs at most the independent charge under the convex cost: 1,380–1,408 ppm, inside all four limits (**proof** for the inequality, **measured** for the number). Zero cells and cells uniform on a fiber both satisfy it.
5. **Two conditional moments per cell almost suffice.** If each P and N cell, given the earlier ones, has mean at most 4,816 and central fourth moment at most that of the reference, and the lawful cells keep their law given all of them, the mean is 1,461–1,493 ppm. That fits 1,498 on all six prefixes, misses 1,492 by 1 ppm on one, and does not fit 1,413 or 1,419 (**measured**).
6. **A second moment alone is useless**, with or without a bound on the mean: one such cell per column already gives 3,200 ppm or more. So is "variance at most twice the reference" as a moment bound: 5,100 ppm.
7. **The convex-order bound of section 4 helps only for few merged weights.** The pairwise merge of one lost factor costs 3.3% per cell, and fits 1,492 for one cell per column but not for all P and N cells (1,566–1,603 ppm). Its worst merge pattern at codimension 64 costs a factor 18, and the constant shift a factor 190.

## 1. Setting

Fix a prefix and a column $j$. Let $s$ be the sum of the energies of the column's four or five T2 image cells. The charge is $c_j(s)$, the buffered charge of [coupling.py](../coupling.py) at center $u_j-224+s$. The column's allowance, width and $u_j$ come from the prefix. They are held fixed, as in [the column-law note](../README.md#what-remains-for-an-arbitrary-root), which lists their universal bounds as a separate open statement. The mean charge of a prefix is the average of $\mathbb E\,c_j(s)$ over the 512 columns.

The reference cell $Y$ has mean 4,816.0 and deviation 396.7. Its central fourth moment has fourth root 521.8. A lawful cell is an independent copy of $Y$. All F cells are lawful, by [uncovered.md, section 6](../images/uncovered.md#6-judgement) with its review. A column of type (cells : F : P : N) has $n-n_F$ cells that may lack a law.

Two changes against coupling.py, both checked against its log. The charge grid runs to center 100,000 instead of 60,000, so that large energies get their real charge instead of the full price. The independent means still agree with [coupling.log](../coupling.log) to the last digit. The **step** cost is the charge as coupling.py evaluates it. The **upper** cost is a convex nondecreasing function above it: take the smallest sequence above the grid values with nonnegative second differences, built left to right, interpolate linearly, and move it one grid step to the left. The grid sequence exceeds the charge curve by at most 18% at any point. The move by one step costs most of the 16 ppm.

## 2. Three inequalities

Write $X\le_{\rm icx}Y$ when $\mathbb E\,g(X)\le\mathbb E\,g(Y)$ for every convex nondecreasing $g$. Let $c$ be convex and nondecreasing.

**Chain (proof).** Order the cells $X_1,\ldots,X_n$. Suppose that for each $t$ the conditional law of $X_t$ given $X_1,\ldots,X_{t-1}$ is $\le_{\rm icx}Y$. Then $\mathbb E\,c(X_1+\cdots+X_n)\le\mathbb E\,c(Y_1+\cdots+Y_n)$ with independent copies $Y_t$.

*Proof.* Put $g_n=c$ and $g_{t-1}(s)=\mathbb E\,g_t(s+Y)$. Each $g_t$ is convex and nondecreasing. Given the first $t-1$ cells, $\mathbb E\,g_t(S_{t-1}+X_t)\le g_{t-1}(S_{t-1})$ by the hypothesis applied to $x\mapsto g_t(S_{t-1}+x)$. Induct from $t=n$ down to 1. ∎

**Model B (proof).** Suppose $k$ cells have marginals $\le_{\rm icx}Y$ and any joint law, and the other $n-k$ cells are independent copies of $Y$, also given the $k$ cells. Then the charge is at most $\mathbb E\,c(kY+Y_1+\cdots+Y_{n-k})$.

*Proof.* Given the lawful cells the cost is convex and nondecreasing in the sum $A$ of the $k$ cells. The expected shortfall is subadditive, so at every level it is at most $k$ times that of $Y$ for $A$. Equal or smaller expected shortfall at every level is the order $\le_{\rm icx}$, and $kY$ attains the bound. ∎

**Model A (proof).** Drop the independence between the $k$ cells and the rest. Then the charge is at most $\mathbb E\,c(kF^{-1}(U)+G^{-1}(U))$, where $F$ and $G$ are the distribution functions of $Y$ and of $Y_1+\cdots+Y_{n-k}$ and $U$ is uniform. The proof is the same subadditivity applied to the whole sum.

Both bounds are attained when all marginals are the reference, so they are the exact worst cases for a convex cost. For the step cost they are lower bounds on the worst case. The upper cost gives an upper bound. The worst case for the real charge lies between the step and upper columns.

**Moments (proof of validity, measured values).** If a cell is known only through bounds $\mathbb E f_i(X)\le m_i$, the largest $\mathbb E\,h(X)$ is at most $\sum\lambda_im_i+\max_x(h(x)-\sum\lambda_if_i(x))$ for any $\lambda\ge0$. The script minimizes this over $\lambda$ on a grid of step 50 in $x$. The grid makes each value a slight underestimate of the true supremum. The size of that error is not bounded here.

## 3. One column type at a time

Added mean charge in ppm when $k$ cells of every column of the type are arbitrary, on the worst prefix (field). The column's own charge is multiplied by the factor in brackets. The best prefix (two) is 4–6% lower in every entry.

Model A, step cost:

| Type | Columns | $k=1$ | $k=2$ | $k=3$ | $k=4$ |
|---|---:|---:|---:|---:|---:|
| 4:1:3:0 | 96 | 24.0 (1.10) | 82.9 (1.36) | 204.5 (1.89) | |
| 4:2:1:1 | 32 | 8.0 (1.10) | 27.7 (1.36) | | |
| 4:2:2:0 | 32 | 8.0 (1.10) | 27.6 (1.36) | | |
| 5:1:2:2 | 160 | 76.7 (1.22) | 302.2 (1.86) | 770.8 (3.19) | 1,440.5 (5.09) |
| 5:1:3:1 | 48 | 48.3 (1.20) | 183.7 (1.76) | 462.2 (2.90) | 859.4 (4.54) |
| 5:2:1:2 | 16 | 16.1 (1.20) | 61.3 (1.76) | 154.3 (2.91) | |
| 5:2:2:1 | 128 | 73.3 (1.22) | 285.7 (1.86) | 722.1 (3.17) | |

Model B, step cost:

| Type | Columns | $k=1$ | $k=2$ | $k=3$ | $k=4$ |
|---|---:|---:|---:|---:|---:|
| 4:1:3:0 | 96 | 0 | 12.3 (1.05) | 54.3 (1.24) | |
| 4:2:1:1 | 32 | 0 | 4.1 (1.05) | | |
| 4:2:2:0 | 32 | 0 | 4.1 (1.05) | | |
| 5:1:2:2 | 160 | 0 | 29.9 (1.08) | 148.5 (1.42) | 536.9 (2.52) |
| 5:1:3:1 | 48 | 0 | 19.4 (1.08) | 91.8 (1.38) | 323.3 (2.33) |
| 5:2:1:2 | 16 | 0 | 6.5 (1.08) | 30.6 (1.38) | |
| 5:2:2:1 | 128 | 0 | 28.7 (1.09) | 141.3 (1.42) | |

With the upper cost the entries are 3–14% higher. The log has them under `A-upper` and `B-upper`, and it has the per-column charges of every type, prefix and $k$.

A choice of $k$ per type fits a limit when the added charges sum to at most the room, which is the limit minus the independent mean of the prefix.

## 4. Which assignments fit

Room in ppm on the six prefixes:

| Limit | Step cost | Upper cost |
|---|---:|---:|
| 1,498 | 107–134 | 90–118 |
| 1,492 | 101–128 | 84–112 |
| 1,419 | 28–55 | 11–39 |
| 1,413 | 22–49 | 5–33 |

Assignments that fit on all six prefixes, out of 14,400 (**measured**). "Cells" is the largest number of arbitrary cells among them, and "need a law" is 1,680 minus that.

| Model, cost | Limit | Fitting assignments | Cells | Need a law |
|---|---:|---:|---:|---:|
| A, step | 1,498 | 103 | 256 | 1,424 |
| A, step | 1,492 | 90 | 256 | 1,424 |
| A, step | 1,419 | 9 | 96 | 1,584 |
| A, step | 1,413 | 5 | 64 | 1,616 |
| A, upper | 1,492 | 51 | 224 | 1,456 |
| A, upper | 1,413 | 1 | 0 | 1,680 |
| B, step | 1,498 | 3,811 | 1,024 | 656 |
| B, step | 1,492 | 3,654 | 1,008 | 672 |
| B, step | 1,419 | 824 | 688 | 992 |
| B, step | 1,413 | 672 | 672 | 1,008 |
| B, upper | 1,492 | 2,960 | 960 | 720 |
| B, upper | 1,413 | 256 | 544 | 1,136 |

The log lists the maximal assignments for each line. Three readings:

* **Model A.** No assignment has $k\ge1$ in every type. Against 1,492 one of the two large five-cell types, 5:1:2:2 or 5:2:2:1, can take one arbitrary cell per column, together with a little of the smaller types. Against 1,413 only 5:2:1:2, or the two small four-cell types, can.
* **Model B.** $k=1$ in every type is free. $k=2$ in every type adds 105.0 ppm on field. It fits 1,498 (room 106.6) and not 1,492 (room 100.6). $k=2$ everywhere fails both .98 limits. A third arbitrary cell fits only in part of the types.
* **By class.** All P cells arbitrary and all N cells lawful gives 1,563–1,600 ppm in model B and 2,611–2,698 in model A, so it does not fit. All N cells arbitrary and all P cells lawful gives 1,399–1,428 ppm in model B. That fits 1,492 and 1,498, and fits 1,413 on only part of the prefixes. In model A it gives 1,833–1,885 and does not fit.

Mean charge when every column carries the same assumption, and the largest share of columns that may carry it on all six prefixes when the other columns are independent:

| Assumption on the P and N cells | Mean, ppm | Ratio | Share at 1,492 | Share at 1,413 |
|---|---:|---:|---:|---:|
| Independent reference cells | 1,364–1,391 | 1 | 100% | 100% |
| One arbitrary, A | 1,606–1,646 | 1.18 | 39.5% | 8.5% |
| All arbitrary, A | 4,669–4,827 | 3.4–3.5 | 2.9% | 0.6% |
| One arbitrary, B | 1,364–1,391 | 1 | 100% | 100% |
| All arbitrary, B | 2,409–2,486 | 1.77–1.79 | 9.2% | 2.0% |
| All arbitrary, B, upper cost | 2,490–2,572 | 1.80–1.83 | 7.2% | 0.5% |

## 5. Weaker assumptions

Each row replaces "reference marginal" by something else. "One" means one such cell in every column and the rest independent reference cells. "All" means every P and N cell. Step cost, model B unless stated (**measured**).

| What is known about the cell | One, ppm | All, ppm | Fits 1,492? |
|---|---:|---:|---|
| Nothing (cell at 14,336) | 1.1 units | 23 units | no |
| The cell is zero | 322–328 | 159–160 | yes |
| Raw second moment $\le$ reference | 124,000–125,000 | 2.6 units | no |
| Raw fourth moment $\le$ reference | 15,600–15,800 | 307,000 | no |
| Variance about 4,816 $\le$ reference | 3,229–3,271 | 41,300–41,400 | no |
| The same and mean $\le$ 4,816 | 3,211–3,252 | 41,200–41,300 | no |
| Variance about 4,816 $\le$ twice the reference | 5,127–5,184 | 81,300–81,600 | no |
| The same and mean $\le$ 4,816 | 5,083–5,139 | 81,000–81,300 | no |
| Central fourth moment $\le$ reference | 1,694–1,732 | 5,139–5,276 | no |
| Central eighth moment $\le$ reference | 1,874–1,919 | 6,543–6,850 | no |
| Variance and fourth moment | 1,604–1,639 | 5,134–5,271 | no |
| Mean and fourth moment | 1,390–1,419 | 4,685–4,805 | one: yes, all: no |
| Mean, variance and fourth moment | 1,378–1,406 | 4,685–4,805 | one: yes, all: no |
| Mean and fourth moment, **each cell given the earlier ones** | 1,390–1,419 | 1,461–1,493 | one: yes, all: see below |
| Fourth-moment norm of the whole column, model A | 3,273–3,344 | 11,600–11,900 | no |
| The same and column mean $\le$ reference, model A | 2,891–2,951 | 11,100–11,400 | no |
| Pairwise merged law of section 4 (variance doubled) | 1,410–1,439 | 1,566–1,603 | one: yes, all: no |
| Section 4, 8 weights merged on one digit | 1,397–1,425 | | one: yes |
| Section 4, 64 weights merged on one digit | 24,400–25,000 | | no |
| Section 4, 1, 8, 64 words held at their largest digit | 1,417–1,446; 1,931–1,980; 260,000–265,000 | | 1: yes, 8 and 64: no |

Notes on the rows.

* **"All" for the joint moment rows** means that the sum of the column's $k$ P and N cells is bounded only through the triangle inequality, $\|A-k\mu\|_p\le k\|Y-\mu\|_p$. That is all a per-cell moment bound gives without a statement on dependence. It is why those rows fail.
* **A mean bound is what makes the fourth moment work.** A central moment alone allows the whole cell to sit one width above the mean. With mean at most 4,816 one cell costs 2%, and 1% with the variance as well.
* **The conditional row.** Order the P and N cells of the column. Each has, given the earlier ones, mean at most 4,816 and central fourth moment at most the reference value $521.8^4$. The lawful cells are independent reference cells given all of them. The mean charge is then 1,461–1,493 ppm, a factor 1.071–1.073. On field it is 1,493.0, above 1,492 and below 1,498. The largest share of columns that may be in this state is 100% at 1,498, 99% at 1,492, 27% at 1,419 and 21% at 1,413. With the order reversed, the cell bounded given the lawful cells, one cell per column costs 1,393–1,419 ppm on a sample of 64 columns, against 1,390–1,419 for the stated order on all columns. This sample does not separate the two orders. The same row with the variance added was not computed for more than one cell. By the one-cell ratio 1.010 against 1.020 it should land near 1,440 ppm (**guess**).
* **The merged law.** Two cells with the pairwise merged law have together exactly the law of $2Y$, so "all P and N cells merged" equals model B with half as many arbitrary cells. The review of uncovered.md says the merged law is only an upper bound for a tied factor. The 64-weight row is the worst pattern the theorem of section 4 allows at codimension 64: every dependent word tied to one free word. The theorem as stated therefore closes nothing at the codimensions that linear observations produce. Only a statement about the merge pattern does.

## 6. Dependence on the dense-history margin

The six prefixes are dense histories. Their independent mean $m$ is 1,364–1,391 ppm, and every added charge above is close to proportional to it: each ratio in the summary of the log varies by about 1% or less across the prefixes. So an assumption with ratio $r$ on a share $\varphi$ of the columns fits a limit $L$ when
$$
 m\,(1+\varphi(r-1))\le L .
$$
With $\varphi=1$ the largest dense-history mean that still fits is $L/r$:

| Assumption | $r$ | Largest $m$ at 1,498 | at 1,492 | at 1,413 |
|---|---:|---:|---:|---:|
| Chain of section 2, upper cost | 1.012 | 1,480 | 1,474 | 1,396 |
| One cell with mean and fourth moment | 1.020 | 1,469 | 1,463 | 1,385 |
| All N cells arbitrary, B | 1.026 | 1,460 | 1,454 | 1,377 |
| One merged cell | 1.034 | 1,449 | 1,443 | 1,367 |
| All cells, conditional mean and fourth moment | 1.073 | 1,396 | 1,390 | 1,317 |
| Two arbitrary cells per column, B | 1.075 | 1,393 | 1,387 | 1,314 |
| One arbitrary cell, A | 1.183 | 1,266 | 1,261 | 1,194 |
| All arbitrary, B | 1.787 | 838 | 835 | 791 |
| All arbitrary, A | 3.469 | 432 | 430 | 407 |

The measured $m$ is 1,364–1,391. So the first four rows fit the exhaustion limits on every prefix with 53 ppm or more to spare. The next two are at the edge. The last three would need the dense-history mean to fall by 9%, 40% and 69%, which no retuning of the allowances offers. For the .98 test the chain fits both limits on all six prefixes, by 5 ppm on field against 1,413. The one-cell row with two moments fits 1,419 on all six, by 0.3 ppm on field, and 1,413 on part of them. The other rows fit only part of the prefixes or none.

Three cautions. The limits bound a mean over histories, not each history, so a history above the limit is allowed if others pay for it. The allowances $a_j$ were chosen on these six prefixes; a general proof has to fix them first. A sparse history has zero cells and a lower charge: one zero cell per column brings the mean to 322–328 ppm.

Five-cell columns carry most of the cost. In model A at $k=1$ they add 214 of the 254 ppm, and the type 5:1:2:2 alone adds 77.

## 7. Sufficient conditions, cheapest first

Each condition is about one physical column and one prefix history, with $u_j$, the width and the second moment as in the prefix. Each gives a mean charge below the stated limit on the six prefixes, by the proofs of section 2 and the measured numbers. None is proved for an arbitrary root.

1. **Chain in increasing convex order.** Some order of the column's cells in which each cell, given the earlier ones, is $\le_{\rm icx}$ a reference cell. Cost 1,380–1,408 ppm. Fits 1,498, 1,492, 1,419 and 1,413. A cell that is uniform on a fiber, zero, or a mixture of the two given the earlier cells satisfies it. This is weaker than a joint law and it is the statement to aim for.
2. **A chain for all cells but one, that one bounded by two moments.** One cell per column with mean at most 4,816 and central fourth moment at most the reference, the rest independent reference cells given it. Cost 1,390–1,419 ppm with the step cost. Fits 1,498, 1,492 and, by 0.3 ppm, 1,419. No convex version was computed.
3. **Lawful P and F cells, N cells with a reference marginal.** The N cells have marginals $\le_{\rm icx}Y$ and any dependence among themselves. The F and P cells are independent reference cells given the N cells. Cost 1,399–1,428 ppm step, 1,416–1,446 upper. Fits 1,498 and 1,492.
4. **At most one cell per column with a merged factor**, the rest independent reference cells. Cost 1,410–1,439 ppm step, 1,427–1,457 upper. Fits 1,498 and 1,492.
5. **Conditional mean and fourth moment for every P and N cell**, lawful cells independent given them. Cost 1,461–1,493 ppm. Fits 1,498 only, with 5 ppm to spare, and only under the step cost. No convex version was computed.
6. **At most two cells per column with only a reference marginal**, the others independent reference cells given those two. Cost at most 1,496.4 ppm step on field. Fits 1,498 only. With the upper cost it does not fit.

Conditions that cannot close the bound, however many columns they cover: a marginal law for every cell with no statement on dependence (model A, all cells); a second moment; a fourth moment without a mean; the convex-order theorem of section 4 at codimension 64 without control of the merge pattern.

**How many cells must get more than a marginal.** In model B at most two cells per column may be left with only a marginal, and then only against 1,498. For 1,492 at least 672 of the 1,680 P and N cells need the independent reference law (720 with the upper cost), and for 1,413 at least 1,008 (1,136). If the lawful cells are not known to keep their law given the others, the numbers are 1,424 and 1,616. Today 288 P cells have a marginal law, chosen from the root, and no P or N cell has a joint statement.

## Reproduction

Stage a directory as for [coupling.py](../coupling.py): [reconstruct.sh](../../slices/reconstruct.sh), `inputs.json` from [inputs.py](../../exteriorlaw/inputs.py), and the `.second` files as in [check-prices.sh](../../directl3/check-prices.sh). In that directory run `python3 -B budget.py >budget.log` with numpy available. The full run takes about 25 minutes on one core. Use `--couplings-only` to replay the joint laws, convex upper costs and feasible assignments while skipping the exploratory moment optimizations. The log has one line per prefix, type, model and $k$, then the budget lines, the assignments that fit on all six prefixes, and a summary with the range over prefixes, the ratio to the independent mean and the column shares for the limits 1,498, 1,492, 1,419 and 1,413 in that order.

Checks inside the script: the type counts 96, 32, 32, 160, 48, 16, 128 and the 1,680 P and N cells; mean and deviation of the reference and merged laws; total mass of every column law; the upper cost dominates the step cost at every integer energy; the sequential moment value for one cell equals the direct two-constraint value to 0.2%.

Limits of the method: floating point throughout; the moment rows use an energy grid of step 50; the conditional-moment row uses 22 golden-section steps per multiplier; "upper" is one convex cost above the charge, not the smallest.

## Paper library

IACR search, 28,217 papers, with abstracts, and the claim graph, snapshot `dae075a2…`, 12,001 papers. All queries used generic terms only.

Abstract search: comonotone coupling and convex order of sums of dependent variables; worst-case dependence for a sum with given marginals; moment bounds for rejection sampling without independence; stop-loss order under partial dependence information; convex order of a sum of squares on a coset of a linear code; sums of sub-Gaussian variables that are not independent; martingale conditional moment bounds; sequential coupling and stochastic dominance; Hoeffding's convex-order comparison for sampling without replacement.

Claim graph: comonotone upper bound in convex order; sums with unknown dependence; extremal distributions for moment problems; norm bounds without an independence heuristic; abort probability with dependent coordinates; conditional independence given leakage; sums of dependent sub-Gaussian variables; convex order dominated by an independent sum; conditional law dominated in increasing convex order.

Results:

* [A Note on Sub-Gaussian Random Variables, 2019/520](https://eprint.iacr.org/2019/520). Its abstract states that a sum of sub-Gaussian variables that need not be independent is sub-Gaussian when a certain conditional distribution is sub-Gaussian. This is the same shape as the chain of section 2, with a tail class in place of the convex order. Abstract only; the paper is not in the claim graph and was not read.
* [The Influence of LWE/RLWE Parameters on the Stochastic Dependence of Decryption Failures, 2019/1469](https://eprint.iacr.org/2019/1469). The abstract says the usual failure estimates assume independent coefficient failures and that earlier work has questioned this. The search output cut the abstract at that point. It is a caution, not a tool.
* [LEASH, 2026/2898](https://eprint.iacr.org/2026/2898) came back again for norm bounds without independence, as in [the column-law note](../README.md#iacr-graphify). Not read.
* No record states the comonotone bound, the expected-shortfall argument or a moment-problem bound. These are standard probability and are proved or used directly above.
