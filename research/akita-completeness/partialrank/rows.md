# Probability cost of missing row directions

## Inputs and events

Use [the ideal experiment with the original fp32 schedule](../overlap/argument.md#statement-and-scope). The field is $F=\mathbb F_q$, $q=2^{32}-99$. Write $R_n=F[X]/(X^n+1)$. All intervals below are zero-based and exclude their upper endpoint. The big ring $R_{2048}$ has [two CRT factors](../retained/argument.md#scope) of degree 1,024. Ranks with signs refer to these fields.

Fix an admitted root and ordinary query before drawing the setup and proposals. Take its five radix-128 digits as the $1024\times2560$ matrix $M$ over the big ring. The root images are $T_0=MU$, using the one uniform tape $U$ of 2,560 big entries. At the next step $T_1=S_1 U_{[0,256)}$. In the [corrected assembly](../reference/model.py) each column of the L0 response contributes six balanced radix-eight slots. These fill the first 60 rows $E$ of $S_1$, each of length 256. Given the L0 masks, a passing response fixes $E$ independently of the setup. Openings follow, then eleven slots per raw T0 image starting at offset 16,768. Rows 66 through 108 use only those slots. Row 65 touches the opening and row 109 includes the nonlinear suffix. We avoid both in the new rank tests.

Assume the following conditions throughout.

1. Every row of $M$ is active and at least one column from 43 through 169 is active. These suffice for the [opening estimates](../shortspan/openings.md), [eleven usable L1 blocks](../shiftprice/earlier.md#from-raw-t0-images-to-16-consecutive-outputs) and boundary activity used below.
2. In each big field the columns in $L=[1408,2560)$ span the column image of $M$. Thus arbitrary changes below 1,408 can be balanced on $L$ to preserve T0, by a fixed big-ring linear map. We distinguish a **scalar repair** when the same identities hold over $F$ with every polynomial coefficient retained. The ordinary response can change under the first repair. We [charge its full cost](products.md#the-ordinary-observations).
3. The combined deficit satisfies
$$
 \Delta=(1024-\operatorname{rank}_+ M)+(1024-\operatorname{rank}_- M)\le42 .
$$
The two ranks and the locations of all dependencies may differ.

Use one prospective draw per earlier level. Keep response passes as needed for digit identities. Restore [first-passing domination](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) once on each estimate. A local comparison can discard unrelated stops when its integrand is nonnegative.

## What is needed of the early rows

Set $J_a=[16,256)\setminus[64a+14,64a+53)$ for $0\le a<4$. Let $A(r)$ be the 14 early rows used at physical position $r$ in the [seven early blocks](../rotloss/layout.py). They are arithmetic progressions with step four and first term in $\{0,4,5,6,7\}$. For the four-product proof, test the following on a passing L0 proposal in both factors.

* Each $E[A(r),:]$ has rank 14.
* The early rows $[11,27)\cup[38,54)$ have rank 32 on columns $[32,256)$.
* Put $d_a^\pm=\operatorname{rank}_\pm E-\operatorname{rank}_\pm E[:,J_a]$. For a full-output comparison require $d_a^++d_a^-=0$ for every $a$. For a half-output comparison allow $d_a^++d_a^-\le4$ for every $a$.

Call the relevant event $G$. These tests allow dependencies among early rows. The [result](README.md) also gives a bound with the probability of failing $G$ left explicit. They are analytic events and never run as part of the protocol.

### A sufficient test using the root alone

For each $s=18,132$ put $j_r=s+2r$ for $0\le r<60$. The two 60-by-60 matrices are $E[x,j_y]$. The second lies in both $J_0,J_1$ and in $[32,256)$. The first lies in $J_2,J_3$. If both have full rank all the tests above hold, including zero rank loss.

At step $r$ only the leading square $0\le x,y\le r$ matters. The diagonal slot $256r+j_r$ is a multiple of six, and $j_r+5<256$. Let $c=(256r+j_r)/6$. All other entries in this square use strictly earlier columns $\lfloor(256x+j_y)/6\rfloor<c$. See [lowerSlot and diagonal](PartialRank.lean). For each such step require two distinct indices $i,i'$ of root rows that agree on those other root columns, with the coefficient sum of $M[i,c]-M[i',c]$ odd. Pairs can differ across steps. There is no restriction from this test at columns outside that leading square.

To bound a first failed minor fix all masks except $C_i,C_{i'}$. Each has $2^{128}$ equiprobable values, with 64 stride-32 coefficients in $[-2,2]$ and absolute sum 51. Enumerate $C_i+C_{i'}$, at most $9^{64}$ possibilities. This fixes every other entry of the leading square on passing draws. Indeed the integer response coefficients are bounded by $51\cdot1024\cdot64<q/2$. At a first singular minor its preceding cofactor is nonzero, so the projected diagonal entry is unique, by [oneBadDiagonal](../freeimage/FreeImage.lean) after putting the new row and column first. The empty cofactor is one.

Each projected short slot determines the full slot. Two different short pairs agreeing after projection would give a nonzero sum of squared differences at most $2\cdot7^2$ divisible by $q$. This diagonal is the low slot of its response, so we now know that response modulo eight. Subtract the fixed masks. The difference of the two input multipliers is a unit modulo eight by the [odd-sum argument](../freeimage/rows.md#early-rows). Thus the sum and the low response determine both masks modulo eight, hence exactly by shortness. See [sumAndDifference](PartialRank.lean). No claim about the law of one mask given the sum is needed.

Sum over both signs, two starts and 60 possible first failures. Before passage to the selected draw,
$$
 \Pr[\text{L0 response passes and }G^c]\le240\,9^{64}/2^{256}<2^{-45}.
$$

### A second sufficient test with three products

Alternatively retain just the [mask conditions and column count tests](../freeimage/rows.md#family) with $897\le k\le1024$. Drop the former image certificate. Here the 24 modified rows are $[33,57)$. They and the three common phases give rank 27 on each $J_a$ and on $[32,256)$ since it includes $J_0$, except for the [earlier mask and phase exceptions](../freeimage/rows.md#early-rows) of combined mass below $2^{-37}$. Rows $[38,54)$ therefore have rank 16 there. Each early product used by a single side of the middle estimate has multiplicity at most three. This route uses three B1 products and the half-output calculation. It has scalar repair since columns outside the modified interval are identical and one lies in $L$.

For $k\ge1003$ even the deficit condition follows from the tags. On the $k$ chosen rows an outside column is a common nonzero polynomial times the vector of signed shifts. In each factor it spans this vector since the common polynomial is short and nonzero. Subtract its multiples from each tagged column to isolate the $k$ coordinate directions. Each tag has coefficients at most 14 in magnitude by comparison with an untagged entry in the same column, and has odd coefficient sum. It is a unit in both factors. Both ranks are thus at least $k$.

## Local density and digit count

For any collection of T0 rows, its joint distribution has density at most $q^{1024\Delta}$ relative to uniform independent big entries. A coordinate projection cannot increase codimension. Every nonempty fiber of a linear map has the cardinality of its kernel. See [localDeficit, eventCost and density](PartialRank.lean). We use this factor **once per rank event**, before measuring any of the other T0 rows. It would be invalid to use it for a new conditional distribution given all those other rows.

On the independent reference, enlarge each centered word to the interval $[-2^{31},2^{31})$. The ratio for all words used is at most $(2^{32}/q)^{1024\cdot2048}<2$ by Bernoulli's inequality. The low ten balanced radix-eight digits are independent uniform. Given all ten there are four consecutive top digits, since words with the same low digits differ by multiples of $2^{30}$. Thus a specified lower plane costs three bits per word and a specified top plane costs at least two more. Conditioning on fewer lower planes preserves the upper bound of $1/4$ for a specified top digit.

At row $r$, column $j$ write $256r+j-16768=11i+u$, $0\le u<11$. The eight native layers are indexed by $8u+t$ for $0\le t<8$, each with 256 words. Divide this index by eleven to obtain the group and digit. For a column set $C$ let $b_r(C)$ be $24|C|$ less the number of top layers. A prescribed short row restricted to $C$ therefore costs at least $256b_r(C)$ bits on the grid. Projection into one big factor retains this guarantee by short-slot injectivity. Distinct rows use disjoint raw images whenever $j\ge16$, by [disjoint](PartialRank.lean). The full-column test below uses rows four apart, so the same disjointness holds.

Fix an earlier subspace of dimension at most $p$ on $C$ independently of the T0 images. For $s$ selected rows, failure to gain at least $s-\ell+1$ dimensions means that some $s-\ell$ of them span the others modulo this subspace. Extend a basis by arbitrary rows if needed. In the **independent grid** fix those $s-\ell$ rows. Each remaining row must belong to a fixed subspace of dimension at most $w=p+s-\ell$. At most $w$ pivot slots determine such a projected row. Each pivot has at most $8^{2048}$ short values, by [gridCount](../retained/RowSpace.lean). The remaining $\ell$ rows use disjoint independent words. With $b=\min b_r(C)$, summing over choices and signs bounds the actual failure probability by
$$
 4\binom{s}{\ell}\, 2^{32768\Delta-256\ell(b-24w)} .
$$
The factor four accounts for the grid density and both signs. We have used $q<2^{32}$. The two signs need no common pivot set.

## Rank tests

| Use | Rows | Columns | $p$ | $\ell$ | Minimum $b$ | Gain per sign |
|---|---|---|---:|---:|---:|---:|
| Mixed low and middle | up to six in 68–108 | 16–255 | 0 | 1 | 5,585 | all |
| Middle and spectrum | ten in 68–108, step four | all | 14 | 1 | 5,957 | 10 |
| Raw entropy for B1 | 66–108 | 32–255 | 60 | 2 | 5,213 | 42 |
| Columns unused by B1 | 66–108 | 224–255 | 0 | 32 | 744 | 12 |
| Four products | 66–108 | $J_a$ | 60 | 3 | 4,677 | 41 |
| Three products | 66–108 | $J_a$ | 27 | 2 | 4,677 | 42 |

The [integer checks](bounds.log) include 5,358,577 possible nonempty mixed subsets, five early and late layouts, and all four repair regions. Each line, after its internal unions, costs less than $2^{-7000}$ per region. The tightest comparison has 7,416 bits of margin. At $\Delta=43$ its bound exceeds one. That limit concerns this estimate alone.

For the first two lines expose just T0 and the independent L0 coins. The first 256 tape entries remain uniform by repair on $L$. The relevant T1 rows are fixed linear forms on them. The first line gives the [mixed character comparison](../characters/law.md#the-second-moment-of-a-single-mixed-character) without conditioning on B0 or D0. At a fixed prefix first take the [uniform coefficient bounds](../shiftprice/joint.md#low-digit-cancellation-with-the-raw-term-present) on the raw monomials, remove unretained factors using modulus at most one and keep only the selected blocks. Their nonnegative squared bias now depends on at most six T1 values and the independent mask law. Drop unneeded restrictions before averaging. The earlier $251/250$ transfer still applies.

In the second line the fixed earlier space is spanned by the 14 selected early rows. Thus the ten later products are uniform even given those early products. With $G$, all 24 are uniform together. Use two groups of 12 in the [spectrum bound](../pairenergy/spectrum.md#uniform-images-in-small-groups) and early multiplicity one in the [middle moments](../shiftprice/modes.md#groups-and-retained-masks). Every underlying word occurs at most twice per labelled output by the packing rule. With the tagged test use groups of sizes 5, 5, 5, 5, 4 and multiplicity three as in [the earlier calculation](../freeimage/README.md#numerical-calculation). Each group is a separate projection of the shared setup.
