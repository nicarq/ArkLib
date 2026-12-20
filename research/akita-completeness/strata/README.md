# A family at every positive root rank

For every $k=1,\ldots,1024$ we give a family of tables of rank k in both large fields. The [joint L3 bound](../carriedcost/README.md) for each qualifying table includes the **original** [expected response charge](../residualrank/response.md). The stronger estimate uses all thirteen blocks of the response. The split calculation applies to a larger set of tables.

| Rule | Fraction excepted, less than | $\mathbb E[1_{R_2}D]$ at most | $\Pr[H_3]$ at most |
|---|---:|---:|---:|
| All thirteen | $2^{-246}$ | $27\cdot10^{-9}$ | 0.002202980 |
| Split | $2^{-41114}$ | $5506\cdot10^{-9}$ | 0.002844177 |

Each line holds for **every ordinary query** on each fixed admitted table outside that line's exceptional set. $R_2$ is arrival at the L2 search and $H_3$ is reaching L3 and exhausting its 4,096 coefficient attempts. Use the [same honest shared ideal experiment](../historymass/README.md#experiment), [73,231 bytes](../refs/schedule-catalog.tsv#L94), proposal law, stops and caps. Neither the proof nor the prover tests table membership. The fractions concern the counts below. An application may concentrate on a single exception.

## The tables being counted

Write $F=\mathbb F_q$ with $q=2^{32}-99$, and $R_m=F[X]/(X^m+1)$. A prototype is one row of 512 polynomials with 2,048 canonical field words each. Each polynomial gives five balanced radix-128 digits, making 2,560 entries in $R_{2048}$. Use the following layouts for the 1,024 root rows numbered from zero.

* **Rank one.** Count one prototype V on the whole [sign-compatible alphabet](../repeatcost/tables.md), $16\cdot127^4-99$ choices per word. Use a 64-row cycle with one negative copy and 63 positive copies. Both bounds outside the stated fractions hold simultaneously for all 64 choices of the negative position.
* **Ranks 2 through 64.** Repeat a cycle of length 64. It lists the k prototypes $0,\ldots,k-1$ in order and fills all remaining positions with prototype zero.
* **Ranks 65 through 128.** Repeat a cycle of length 128. At position i in the cycle use prototype $i\bmod k$.
* **Ranks 129 through 1,024.** Use prototype $i\bmod128$ at indices $0\le i<n=1152-k$. Fill the suffix at $n,\ldots,1023$ with prototypes 128 through $k-1$ in order. The last case $k=1024$ allows all canonical tables.

For $k>1$ count all $q^{k\cdot2^{20}}$ assignments of the k prototypes, using only positive copies. We include the tables of deficient rank in the exception. The result does not assign a probability to all tables of a given rank. At rank 1,024 [a more specialized count](../earlywide/all.md) has a smaller exception. At rank one [the earlier split result](../repeatcost/README.md) permits any 256-periodic signs.

## Sufficient tests for a fixed table

The setup consists of uniform entries $U_c\in R_{2048}$. Let $X_i$ be the T0 product of prototype i with U. Write $S_1$ for [the first packed successor](../reference/profiles.cpp#L57) and T1 for its products with the same setup. All ranks are taken in each of the two large fields separately. All intervals below are half open.

1. The k prototypes have rank k on columns $[1408,2560)$. Thus X is a vector of independent uniform products. Conditional on X, every change below 1,408 can be repaired on the tail and the entire prefix remains uniform.
2. On a prospective L0 pass require [the early rank and both opening tests](tables.md#the-early-tests). Allow raw failure $2^{-100}$ plus the $2^{-128}$ exception for a zero aggregate mask. Use the actual joint law of the masks and X.
3. For all thirteen blocks require [the five opening rows](cycle.md) to have independent projections modulo the twelve specified vectors on the first 235 entries. The split bound needs no such test.

The [table count](tables.md) verifies these conditions outside the respective fractions. The [rank argument](products.md) turns them into the joint projections of T1 even where the final fresh labels occupy only part of a row. The [image comparison](images.md) covers all 300 T2 positions. The [response argument](response.md) checks both sets of price inputs. The conclusions are bounds on the joint masses before conditioning on selection. They make no claim about the chance of later failure.

Run [`bash check.sh`](check.sh) in this directory with Python 3.11 or later, Lean 4.36 and the project Mathlib build. The script compiles [the cycle lemma](Shift.lean) and matches all eleven axiom reports. [Layout](layout.py) checks the column and label geometry, [count](count.py) checks the rational estimates and [a second calculation](control.py) tests the main steps in the other direction. The probability implications are written arguments.
