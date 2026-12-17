# The second transition and the aggregate tails

This continues the [local observation argument](argument.md). Each row calculation uses its own marginal of the original experiment. No global ordering of all these disclosures is assumed.

## A packed row built from linear observations

An L2 source block has 1,024 entries of $R_{128}$. Let it consist of eight base-16 planes per scalar of a vector $z=LU$ of 16,384 raw field scalars followed by trace packing. Here and below "followed" means application of a map to the digits. The source $s$ determines $z$ since the packing is invertible over the odd field and the digits recompose modulo $q$. The same argument allows some fixed parts beside $z$. Assume the setup entries in A2 are uniform before observing $z$ and let $d$ be its scalar rank. No lower bound on the rank of the root has been used.

Conditional on $z$, the outputs of interest are all ten $R_{128}$ products of the disjoint A2 rows with the same $s$. A failure of joint surjectivity means some nonzero output functional pulls back into the row space of $L$. Restrict this pullback to one A2 row and one component on which that functional has nonzero multiplier $\lambda\in\mathbb F_{q^{64}}$. Other output rows contribute zero on the restricted setup slots. Using the field trace pairing and dividing by $\lambda$ places the projection of $s$ in a **fixed scalar space of dimension at most $d$** for this choice of row, component and multiplier. Choose at most $d$ scalar pivot coordinates in the monomial basis of this component. Each coordinate is $a\pm ib$ for two physical coefficients in $[-16,16]$, with at most $33^2$ possibilities. By shortness the projection determines $s$, then $z$. Thus under uniform setup,
$$
 \Pr[\text{rank failure}]\le20q^{64}(33^2/q)^d<2^{-19450}\qquad(d\ge1024).
$$
The [calculation](bounds.py) uses $33^2<2^{11}$. The union runs over one nonzero component multiplier, without enumerating functionals of the whole output. The argument bounds rank failure before fixing the observations. On the good observations the ten outputs are jointly uniform. For zero rank in the applications below the source is fixed. A nonzero fixed source yields ten uniform images via one unit coefficient in each matrix row. A zero source contributes zero.

## T2 blocks covered without a root rank assumption

The [actual geometry](blocks.py) places Z1 in the first 12,288 entries of S2, E1 in the next 3,520 and T1 in the next 14,080. A block of 1,024 therefore has the following properties.

* Blocks 12 and 13 use E1 partials on S1 rows 0 through 63, 32 polynomials per partial after digitization and packing. These S1 rows depend only on the fixed data in the one-draw experiment. The L1 point is fresh on the direct route. Equation (57) makes these two S2 blocks fixed.
* Blocks 16 through 22 each use half of one T1 polynomial, seven complete ones and half of the next, from T1 indices 4 through 60. The halves each contain 1,024 whole scalar decompositions because there are eight 256-scalar native groups in a T1 image. Those T1 rows have fixed S1 inputs. All used values are linear in the setup. Either they vanish or one comes from a nonzero short S1 row, so the scalar rank of this block's observations is at least 1,024. The packed-row argument applies with **no requirement that the different T1 images be independent**.

This gives 90 T2 polynomials, ten within each of nine blocks. Their separate energy estimates can be summed. Joint sampling of all 90 does not follow.

## Extension using a local rank test on the root

For each target separately, let $I$ be the root rows whose T0 values contribute to that target. Let $M_I$ be those root digit rows. In **both** components at degree 2,048, test
$$
 \operatorname{rank}(M_I[:,640:2560])=\operatorname{rank}(M_I).
$$
Then $T0_I$ is independent of the first 640 setup entries. Indeed the tail columns span the whole image, so their uniform contribution absorbs the shift from the first 640. For a convenient sufficient test use all 1,024 root rows at once. The local test can also pass when the global one fails. For example, a full rank root with the 1,024 isolated unit columns at indices 640 through 1,663 passes the global test. Such a root is admissible as a data shape by placing one scalar $128^{j\bmod5}$ at position $\lfloor j/5\rfloor$ for each assigned column $j$ in its respective root block. No typicality assumption is made.

The entire A2 and A1 views are inside this 640-entry prefix. Freeze only the required T0 observations.

* The T1 inputs for blocks 23 through 28 are then fixed. They use S1 rows 60 through 108 and exclude the suffix. The same linear-observation count applies as above.
* Block 14 holds E1 from S1 rows 64 through 95. It is fixed after those rows' T0 inputs and the ordinary point are fixed.
* Each Z1 position uses the corresponding position in all 110 S1 rows. The suffix occupies at most positions 128 through 194 in S1 row 109. The [response columns](blocks.json) for blocks 0 through 5 and 10 through 11 avoid this range. These eight S2 blocks therefore become fixed after revealing the contributing T0 values and fixing the one-draw challenges. If a position would overflow, extend the map to a fixed default on that invalid local input and include the actual event only on success. This device never changes a real execution.

The residual cases for this test are blocks 6 through 9, 15 and 29. All involve a suffix. The test does not impose any additional public requirement. It partitions the proof by properties of the fixed input.

## The aligned root that exhausts the A2 setup

The [earlier root](../compression/examples.md) has $T0_j=U_j$ for $0\le j<640$ and zero thereafter. Full disclosure leaves no A2 randomness. A local calculation still recovers 23 of the 30 block energy bounds, including one deterministic zero.

### Response blocks

For each suffix-free Z1 block expose the set of contributing setup entries in the [table](blocks.json), between 78 and 81 of the 640. Each A2 output row occupies 64 degree-2,048 setup entries. It has at least 14 choices of a complete Z1 position for which all three associated setup entries are unexposed. Select one deterministically per output row. Its three response planes occupy 48 degree-128 polynomials.

At that position the Z1 response is nonzero except on mass below $2^{-5631}$. To prove this, use its contribution from S1 row 66. Its 2,048 digits come from eight native base-8 planes in at most two groups of 256 uniform T0 scalars. Neither group is used by a different S1 row at the same position. The fixed embedded L1 challenge in this row is a nonzero short polynomial, hence a unit. With the other contributions fixed, vanishing determines all 2,048 digits. Injectivity comparison gives probability at most
$$
 8^{-2048}(2^{33}/q)^{512}<2^{-5631}.
$$
This count precedes exposure. On passing candidates a nonzero response yields at least one nonzero short packed polynomial in the unexposed group. Conditional on the exposed values the ten output rows thus have independent pivots. The 80 choices charge at most $80\cdot2^{-5631}$. We need no independence between the choices.

### T1 image blocks 23 through 28

Use the [address certificate](aligned.py). For each block expose exactly the active T0 rows supplying its nine T1 inputs. This fixes some entire A2 rows, named in the fourth column. A2 rows are numbered 0 through 9.

| Block | Exposed degree-2,048 indices | Variable T1 inputs | Entirely fixed A2 rows | Minimum eligible degree-128 positions in each remaining row |
|---:|---|---|---|---:|
| 23 | $[0,82)$ | 65–68 | 0 | 448 |
| 24 | $[58,268)$ | 68–76 | 1, 2, 3 | 832 |
| 25 | $[244,454)$ | 76–84 | 4, 5, 6 | 832 |
| 26 | $[430,640)$ | 84–92 | 7, 8, 9 | 736 |
| 27 | $[616,640)$ | 92 | none | 64 |
| 28 | empty | none | none | zero input |

Here "variable" labels T1 products whose source uses active T0 digits. Block 23 also uses the fixed-input linear T1 products 60 through 64. All contributions from T1 rows 93 through 108 vanish. For block 27 only half of T1 row 92 occurs.

1. **Make the variable T1 images fresh given the exposed data and the fixed-input products.** In each of the two degree-2,048 components impose the equations for the fixed-input products and then successive variable products. The current S1 row has at least 56 available setup columns whose source data are T0 digits and whose complete feeding native groups do not straddle an S1 row boundary. This excludes the first and last two columns and counts even the partial row 65 correctly. On these columns there is a nonzero direction killing the at most eight preceding products. Pick it before inspecting the current row's pivot digits. Freeze all independent native groups except the one or two touching a nonzero pivot column. No preceding row used those groups. Compare those complete groups with independent base-8 digits at total cost at most $(2^{33}/q)^{512}$. In the comparison, fixing every digit except the 2,048 in the pivot column leaves at most one assignment that kills the current product, by shortness in one component. Thus the exceptional mass per test is at most $2^{-5631}$. After this test passes the variable T1 vector is exactly uniform conditional on the exposed T0 values and the fixed-input products. It is the **joint** vector for this single target block.
2. **Handle the remaining A2 rows.** Fix the T1 images, keeping the setup uniform on the resulting affine space. A rank failure for the collection of remaining outputs restricts a nonzero multiplier on one such row and component, exactly as in the packed-row proof. Restrict further to positions where the setup is still outside the T0 exposure and the source comes from variable T1 data. These positions occur in whole groups of 16 degree-128 entries, each carrying the eight planes of 256 independent raw scalars. Write $m$ for their count in entries and $\ell$ for the number of fixed-input plus variable T1 products used. The projected observation rank is at most $2048\ell$ since the T0 reads have zero restriction there. The same pivot count gives at most $2^{11\cdot2048\ell}$ patterns for fixed multiplier. Each pattern determines $16m$ uniform T1 scalars, before fixing T1. The exponent margin $32\cdot16m-11\cdot2048\ell-2048$ is at least 8,192 in every nonzero case, with the multiplier cost included. The factor $(2^{32}/q)^{16m}$ is below two. On good leaves these A2 outputs can therefore be replaced by independent uniform polynomials alongside any functions of the observed T0 and T1 products.
3. **Return to the entirely fixed A2 rows.** Those products depend only on the exposed entries and on T1. For an upper estimate first replace the remaining outputs as in step 2, then drop the successful rank-test indicators from the nonnegative expression when the relevant conditional distribution has been replaced. By step 1, variable T1 images can be integrated as independent uniform values, leaving the original distribution of the exposed entries and fixed-input products. For blocks 24 through 26 there are no fixed-input products. The entirely fixed rows now come from disjoint uniform U entries independent of the source. They give uniform outputs unless the source is zero, which costs at most $q^{-1024}$ by the fresh image coordinates. For block 23 hold the independent variable T1 values fixed. The fixed-input products are linear observations on the original U. Their used halves and whole values together have rank zero or at least 1,024. In the positive-rank case the packed-row proof with a fixed offset applies to row 0. In the zero-rank case the source is fixed given the new variable values, with the same zero-source charge. The order of these replacements matters. Replacing the setup itself by an independent tape would be unjustified.

[Exact counts](aligned.json) and the union bound in [aligned.py](aligned.py) charge these steps less than $2^{-5600}$ before selection and change of measure.

## Digit energy bounds

For $n$ uniform scalars use the [asymmetric full-field decomposition](../witness/input/decomposition.rs#L15), which is injective into eight base-16 digits per scalar. The actual packing groups digits with weights $1,2,2,2$. The coefficient order and the 256- or 128-scalar native widths preserve these weights. For $v>1$ put $B_w=16^{-1}\sum_{j=-8}^7 v^{wj^2}$. The energy $E$ satisfies
$$
 \Pr[E>u]\le \left[(2^{32}/q)^4 B_1^8 B_2^{24}v^{-\lfloor u/(n/4)\rfloor}\right]^{n/4}.
$$
This compares with independent balanced digits by counting strings, with one density charge per field scalar. For ordinary T1 rows use $n=2048,v=1.0038,u=696000$ to obtain $2^{-218}$. For each covered T2 block use $n=1280,v=1.0046,u=449000$ to obtain $2^{-223}$. Each bound is strict.

For the T1 single-entry edge, any 128 raw output scalars are uniform on a good observation. Therefore the 128th moment of $(E-301n)$ equals that under independent uniform **field scalars**, by expanding a power of a sum of one-scalar functions. Compare that nonnegative moment with independent uniform **digits** at cost $(2^{32}/q)^n$. The digit reference mean per field scalar is $8\cdot(7/4)\cdot21.5=301$. For one digit use the moments of $2j^2-43$ over $-8\le j\le7$. Combine by binomial convolution for $2n$ weight-one and $6n$ weight-two digits and divide by $2^{128}$. Markov at $u=735000$ gives less than $2^{-247}$. The [tests](test_carry.py) independently recover that exact rational moment by the cumulant recurrence.

At most eight of the first 109 T1 rows require the larger threshold. The last row costs at most $128\cdot224\cdot64=1,835,008$ deterministically, even with arbitrary compression and quotient data. This gives $101\cdot696000+8\cdot735000+1835008=78,011,008$.

Sum these tails and all stated exceptions. [blocks.py](blocks.py) uses 109 ordinary and eight exceptional tails, all 24 possible covered T2 block tails and the larger of the required error budgets, then the safe selection factor 1.009. This intentionally double counts a few terms. The uniform joint mass is below $2^{-211}$. The [eighth-moment estimate](../extension/notes.md) gives a likelihood ratio $L$ with $\mathbb E L^8<4$, so Hölder yields $4^{1/8}2^{-211\cdot7/8}<2^{-184}$. This is a bound on the exceptional digit energies. It is not a bound for exhaustion at all subsequent levels.
