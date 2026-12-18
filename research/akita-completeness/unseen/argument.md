# Recovering the last four comparisons from the product bits

## Claim and scope

Use the [fixed root and ordinary query experiment](../response/response.md#experiment) and its corrected fp32 schedule. All indices start at zero. Let $F=\mathbb F_q$ for $q=2^{32}-99$ and $R_n=F[X]/(X^n+1)$. The setup consists of **one** uniform tape $U$ of 2,560 entries in $R_{2048}$. The prover uses the same addresses across folds. Work with one proposed draw per earlier level and fixed independent coins. Keep response passes as needed for the digits. Apply the previous first-passing factors only at the end.

For the input classes below we can use two more uniform comparisons in block 29, on the pairs $(0,2)$ and $(3,1)$. The total new exceptional mass before transfer is below $2^{-505}$. This removes the [preliminary rank condition on row 108](../response/boundary.md#a-conditional-extension-for-the-first-four-outputs). The proof gives a separate local comparison for each pair. It does not condition on a complete history or assume independence between parts.

Write $M$ for the root digit matrix in $R_{2048}^{1024\times2560}$, with $T_0=MU$.

* **Periodic.** For $p=1,2,4,8$ let $M[i,j]$ depend only on $(i\bmod p,j\bmod5)$. Require rank at least $\lceil p/2\rceil$ over each of the two big CRT fields. For the combined 300-image conclusion also require nonzero rows at the four response anchors 862, 864, 959 and 961. The new comparisons on block 29 alone do not need this last condition. The row partial openings repeat with period $p$ since every row uses the same within-row evaluation. Allow any fixed ordinary query.
* **Repeated bands.** Use [repeat](../response/fixture.py), with all entries of row $i$ equal to $(-1,1,2)[\lfloor i/128\rfloor\bmod3]$. Allow any fixed ordinary query.
* **Two row types.** Use [two](../response/fixture.py). All entries are one except that column 1,408 increases by one for $i\bmod128\ge59$. Require $E_0=0$, as in the fixed example. The argument for this class uses that condition.

These all meet the [296-image hypotheses](../response/prices.md#the-spanning-class). Columns from 1,408 onward span over $F$ by repetition, including the exceptional column itself. There are active columns in 43–169 and active rows in 990–1011. For the response anchors, use matching later positions with the same residue modulo $p$ for periodic roots, and any later position in the band for repeated bands. In the two-type case, the observed positions below 59 see only the first type and the anchors use the second. The two images are independent by the exceptional column. The response test is the fresh-image one here.

## The available data

Use the [assembly](../moving/history.hpp#L175) with [corrected radices](../reference/model.py), [band cuts and packing](../law/prefix.hpp). The measurements fixing $S_1$ are the [L0 observations](../fifteen/argument.md#exposing-just-the-data-needed-by-this-block), starting with $T_0$. The row length in $S_1$ is 256 big slots. Responses occupy slots 0–15,359, openings the next 1,408, and the T0 images the next 11,264. The suffix in row 109 starts at column 128. Let $T_1=S_1 U$.

In block 29 of $S_2$ the layout in big slots is as follows.

| Offset | Contents |
|---|---|
| 0–11 | Last T1 digits |
| 12–13 | Consistency term fixed by the coins and $S_1$ |
| 14–21 | A1 quotient |
| 22–26 | Quotients of the four B1 products and D1 |
| 27–42 | Bits of the concatenated four reduced B1 products |
| 43–46 | Bits of the reduced D1 product |
| 47–52 | Further chain data and partial padding |
| 53–63 | Zero |

Each width-256 product reduces in $R_{256}$. Bits are the negatives of the bits of the canonical residue of the negation. The B1 words interleave across the four products, plane first. Use the **whole** 20-slot region. The 40,960 logical bits determine all 1,280 raw words and in particular the last two B1 reductions. The final packing acts invertibly on each group of 128 scalars.

Three steps suffice.

1. Show that some T1 rows have many possible values given the L0 observations.
2. Except on small mass, after **all T1** the pair of B1 reductions in bands 2 and 3 has rank 512. This supplies a point mass bound on the bits before observing B1.
3. A failed comparison on a T2 pair would put those same bits on a short list determined before B1. Count that event, then expose all products to obtain the local comparison.

At each step the observations are affine with earlier observations fixed. A uniform tape conditional on an attained observation is uniform on its solution space. In particular a linear image of rank $r$ has point masses $q^{-r}$. The charge for a failed rank test is evaluated **before** conditioning on the success of that test.

## A dimension fact used twice

For a functional of a product sum to vanish on the remaining kernel, its pullback must belong to the span of the observation functionals. Restrict both to any chosen space of variations. A whole big-product observation on that space contributes at most 2,048 scalar dimensions when the variation is an $R_{2048}$-linear map. Its observation span is stable under simultaneous rotation.

Use the two factors $X^{n/2}=\pm i$ with $i^2=-1$ at $n=128,256,2048$ as in [the factor calculation](../frequency/argument.md). For a functional supported on a single small factor the pullback has the corresponding dual pair relation $P$ in every native slice. If a rotation-stable observation span $W$ has dimension $d$, then $\dim(W\cap P)\le d/2$. Rotate this intersection by $n/2$. The two spaces are disjoint because a shared vector would have consecutive ratio equal to a square root of minus one along a chain of length $4096/n$. Its end must equal both the initial value and its negative. The two lengths are 32 and 16. See [separate and halfDimension](../frequency/Frequency.lean) and [separate256](Binary.lean). If the observation span also includes $e$ arbitrary scalar observations, the bound becomes $d/2+e$ by taking the quotient by $W$ ([dualBudget](Binary.lean)).

A projected pair of short coefficients determines the pair over $F$ since a collision would give a sum of two squared differences divisible by $q$, smaller than $q$. Thus there are at most 256 possibilities per pivot for two base-16 digits. For two bits there are only four. For packed bits first undo the invertible change on the projected coefficient pairs using [packedPair](../frequency/Frequency.lean). With both factors active, undo the whole linear functional and the packing before picking pivots. Translation by known vectors does not change these counts.

## Step 1. Entropy in T1

**Periodic family.** Every slot in rows 66–108 comes from the same repeating string of $11p$ big T0 slots. Moving one row shifts by 256, which has $p$ orbits of length 11 on that string. Consider rows 66–76 on columns 88–175, which contain at least one full period. In each big CRT field, a row rank of at most five would make the orbit of the string satisfy a monic recurrence of degree at most five dividing $X^{11}-1$. Indeed the first linear dependence of successive shifts gives the minimal annihilator, and polynomial division proves divisibility. There are at most $2^{11}$ monic divisors. For a fixed one, five entries per orbit suffice to reconstruct every projected slot ([recurrence](Binary.lean)). Each entry has at most $8^{2048}$ short preimages to choose from, and its projection distinguishes them. All slots recover the raw $p$ images by digit recomposition.

The raw images are uniform on an image of scalar dimension at least $2048\lceil p/2\rceil$. Hence the mass of either bad sign is at most
$$
  2\cdot2^{11}8^{5p\cdot2048}/q^{2048\lceil p/2\rceil}<2^{-4083}.
$$
On the good event each sign gives rank at least six.

Vary $U_j$ for $88\le j<176$, subtract the same changes at $j+616$, then restore T0 by balancing the five column classes on addresses at least 1,408. These last corrections also preserve the ordinary L0 response relation, since the response has identical multipliers within each column class. All B0 coefficients repeat after $11p$ big addresses and the D0 ones after 11, since $p$ divides eight. The first binary stage at L0 reads at most the first 32 big entries. Thus none of the L0 measurements changes. The late corrections avoid T1. The T1 tuple on rows 66–76 therefore has conditional rank at least $6\cdot2048$ after the L0 observations.

**Two row types and repeated bands.** We use a different rank proof. For one nonzero type its T0 image is uniform on $R_{2048}$. Consider the circulant of its eleven base-eight slots in either big factor. Fix all digits except the lowest plane of the first 256 words. That plane changes just slot zero, by a polynomial of degree below 256, injective after projection. The determinant is a degree-eleven polynomial in this slot with leading coefficient $\pm1$ by the unique permutation of its occurrences. At most eleven settings spoil invertibility. Keeping the other ten planes of these words costs at most $8^{10\cdot256}$ choices. There are at most two relevant types and two signs. The union costs
$$
    4\cdot11\cdot8^{10\cdot256}/q^{256}<2^{-506}.
$$
No independence of the types is used. In the repeated case they are scalar multiples.

On columns 88–98 inclusive the following rows are distinct rotations of the indicated type. The [index check](bands.py) tests every slot.

| Case | Rows | Type | Count |
|---|---|---:|---:|
| Two row types | 68, 69, 70, 74, 75, 76 | 1 | 6 |
| Repeated, earlier band | 71–76 | 1 | 6 |
| Repeated, later band | 93–98 | 2 | 6 |
| Repeated, both bands | 77–81 and 93–98 | 2 | 11 |

For repeated bands vary columns 88–215, compensating each at $j+1056$. B0 sees the same digit positions within a constant band. D0 sees the same positions six bands later. T0 and the ordinary response are preserved since all columns agree. For two types vary 88–175, repairing on column 1,409. D0 vanishes. The eight B0 measurements coincide, because all eight bands contain the same pattern. Preserve their common ordinary product by imposing at most 511 scalar constraints. These are the only extra constraints on the variations at this point. Thus the table gives conditional scalar ranks at least 2,048 times the count, less 511 in the two-type case.

## Step 2. Two reduced B1 products

With $S_1$ fixed, expose all T1. The rank of the two reduced B1 products on the residual kernel is now determined. Their multipliers are the base-16 digits of T1. On a big address $j$ the two bands read rows
$$
        55+\lfloor j/8\rfloor,\qquad 82+\lfloor j/8\rfloor .
$$
Eight consecutive addresses starting at a multiple of eight give all 16,384 digits for a row. The late repairs in step 1 miss these products.

If rank is below 512, choose a nonzero dual on the pair. Choose one small factor where its coefficient pair $(a,b)$ is nonzero. Equivalently, on that factor the pullback reads $a x+b y$ for corresponding projected digits of the two rows, using the nondegenerate field pairing. We count the possible digit sequences before seeing T1.

For the periodic family the T1 rows repeat after eleven throughout rows 66–108. The two row indices differ by 27, a single cycle modulo 11. Given the projected pullback and one projected row, recover all projected rows around the cycle, proceeding in the direction with nonzero multiplier. If only one coefficient is active the pullback itself suffices. Each projected row has 8,192 digit pairs. The rotation-stable part of the T1 observation span has dimension at most $33\cdot2048$ on our variations. The first 60 rows of $S_1$ have at most 15 phases of the 30-slot response, the next six cost six rows, the T0 region eleven and the suffix one. By the dimension fact, at most $33\cdot1024$ pivots suffice for one factor.

For the two-type input the row period is again eleven in the T0 region. Use 22 rows in place of 33, allowing three phases of the response, its one exceptional row, six opening rows, eleven image rows and one suffix row. Charge the common B0 product as 511 more pivots and subtract 511 from the T1 rank.

For repeated bands use 24 rows. There are three response phases, six opening rows, and only three internal rows (76, 87, 98) crossing a band boundary. Other whole T0 rows are 11-periodic in the column direction and span at most eleven dimensions over the big ring. Add the last row. On addresses 88–215 the two bands use 66–81 and 93–108. T1 repeats after 33 rows in this region. If both coefficients are active, seed rows 93–98 and recover 66–81 in order. For the first six equations the other row is a seed, then it is the row six earlier. See [triangular](Binary.lean). If just one coefficient is active, retain only its band and use that band's six-row lower bound.

In the table $d$ counts big observation rows, $s$ projected seed rows, $e$ arbitrary observations and $h$ the row count for the raw entropy bound.

| Case | $d$ | $s$ | $e$ | $h$ |
|---|---:|---:|---:|---:|
| Periodic | 33 | 1 | 0 | 6 |
| Two types | 22 | 1 | 511 | 6 |
| Repeated, one coefficient | 24 | 0 | 0 | 6 |
| Repeated, both | 24 | 6 | 0 | 11 |

For a fixed dual and sign the projected pullback lies in a known space, independent of T1. A pullback coordinate can have more than 256 possibilities when both coefficients are active. Take pivots in the **preimage on the projected digit rows**. Its dimension is bounded by the span dimension plus the seed dimension, by the reconstruction just proved. Each of those pivots really is one projected digit pair. This preimage argument works for every line.

Union over the dual and sign. The resulting bound per line is
$$
  2q^{512}256^{1024d+8192s+e}/q^{2048h-e}.
$$
The sum needed in each case is below $2^{-39000}$ by [paths.py](paths.py) and [bands.py](bands.py). A sign supported on just one band need not agree with the other sign. The one-sign argument works even then.

## Step 3. The binary list

Fix the L0 measurements and T1 on the good rank event. The reductions of B1 bands 2 and 3 are now jointly uniform on $F^{512}$. Each specified pattern of the twenty binary slots thus costs at most $q^{-512}$. Do **not** fix their values yet.

To fix $S_2$, finish by measuring the ordinary A1 response relation, B1 and D1 products, then both binary stages. This gives a uniform affine fiber on which the source for block 29 is fixed. If a pair has deficient rank, take its first active output functional in the indicated order. Vary that row's twenty addresses $64a+27,\ldots,64a+46$. Use compensating columns avoiding every output with a potentially nonzero functional, except for known source slots 0–13 and 53–63 of the active output in the two special cases. These contribute a known translation to the pullback. A row earlier in the pair has zero functional, so its tape is available.

For periodic roots view column $j$ as an edge between residues $j\bmod30$ and $j\bmod11p$. Replace each target edge by a path through available columns at least 16. Subtract, add and subtract alternately along it. The two residue totals vanish. This preserves every T1 row except possibly 65 and 109. It also preserves T0, the ordinary root response, B0 and D0 by periodicity. [paths.py](paths.py) constructs all 320 paths. The order matters at period eight.

For repeated bands, [bands.py](bands.py) uses a residue modulo six and a second vertex recording the residue modulo eleven, the half of the row and the opening bands of the regular rows. Each change is also compensated at $j+1056$. Leave row 109 and at most one opening row (64 for output 0 or 61 for output 1) to be charged. For two types, use the residue modulo six and the residue modulo eleven with boundaries at 128 and 137. The earlier switch at 9 is outside the allowed addresses. Repair T0 on 1,409. Leave only row 109 and charge the common B0 product. The symbolic check verifies all regular rows for each path. The [physical reconstruction](physical.cpp) repeats the test against actual coefficients.

The following observations can still constrain the twenty independent variations.

| Observation | Scalar dimension |
|---|---:|
| Common B0 product, two types only | 511 |
| First L0 binary product on B0 bits | 255 |
| Exceptional T1 rows | at most $2\cdot2048$, or $2048$ for two types |
| High part of A1 | 2,047 |
| Four B1 products and D1 | $5\cdot511$ |

Fixing B0 fixes its binary multiplier. The other L0 binary products read only earlier addresses. A1 vanishes after reduction, so the high part suffices given T1. B1 and D1 have known multipliers from T1 and $S_1$. The L1 binary stages read only addresses below 16, and their multipliers are fixed by preserving the preceding products. Thus the span in this table is specified **before the B1 reductions**. Freezing already measured rows in the variation merely means intersecting with the kernels in the table. It does not require their coefficients to be independent.

For both active factors the scalar budget is at most 8,953. For one active factor apply the dimension fact to the exceptional whole T1 rows only. The compensations are scalar column identities, so those rows still give a rotation-stable span. The resulting budget is at most 6,905. The two-type budgets are smaller. Undo the active functional on the source slots. For both factors each pivot is one bit, for a single factor it is one projected bit pair. Taking the four possible active rows gives the final bound
$$
  4\left(q^{128}2^{8953}+2q^{64}4^{6905}\right)/q^{512}<2^{-522}.
$$
No price for an unobserved second functional is needed since it vanishes on these variations. Off this event, each pair separately has full rank on its final observation fiber, so its two images are uniform there. Adding the previous two rank errors gives the claim.

Use the [old two-pair prices](../response/prices.md#justification-of-the-two-score-tests) unchanged since all four rows have the same price type. The new charge is smaller than the reserved $2^{-126}$. In particular the energy of all 300 images exceeds 12,840,000 jointly with reaching L3 on mass below $2^{-77}$ for these roots. The same reservation suffices for the [earlier test](cost.md) with the selected-draw law. This comparison still leaves the distribution of the rest of $S_2$ open.
