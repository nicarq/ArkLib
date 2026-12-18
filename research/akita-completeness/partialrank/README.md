# L3 with dependent setup images

A fixed rank-1,003 root with **1,024 distinct rows** can have every individual setup image determined by the other 1,023. The [example below](#two-related-examples) has this property. The joint probability of reaching L3 and exhausting the 4,096 coefficient attempts is at most **0.6058%** on its whole input class. A polynomial variant breaks the old scalar repair assumption in all 1,408 early columns. Its bound is **0.6149%**.

The [direct fp32 schedule](../refs/schedule-catalog.tsv#L94) still has **73,231 bytes**. This analysis changes no prover, verifier, parameters, transcript, setup or attempt count.

## Statement

Fix an admitted root and ordinary query before the [ideal shared setup experiment](../overlap/argument.md#statement-and-scope). Write $J$ for arrival at L3 and $H$ for exhaustion of its coefficient proposals. Assume the [activity, column span and combined rank deficit conditions](rows.md#inputs-and-events). The two big CRT ranks may lose at most 42 directions in total. The missing directions can occur anywhere. Apply any line whose remaining hypotheses hold.

| Sufficient condition on the input | Last four comparisons | Upper bound on $\Pr[J\land H]$ |
|---|---|---:|
| [Two early minors](rows.md#a-sufficient-test-using-the-root-alone) with scalar repair | Full outputs | **0.6058%** |
| Same minors with repair over the two CRT fields | Separate halves | **0.6149%** |
| [Earlier tagged mask family](rows.md#a-second-sufficient-test-with-three-products), 897–1,024 tags, no specified independent image set | Separate halves | **0.6845%** |

There is a further reduction for roots meeting only the three common assumptions. For **one prospective L0 proposal** define $p_G=\Pr[\text{L0 response passes and }G^c]$ using the [early rank tests](rows.md#what-is-needed-of-the-early-rows) alone. Then
$$
 \Pr[J\land H]\le 0.006149+1.009\,p_G .
$$
For scalar repair and the stricter $G$ replace 0.006149 by 0.006058. The estimate on $G$ uses the same proof as the first two lines. Charge its complement by first-passing domination, even if some later step would stop. For example $p_G\le0.0038$ suffices for a joint bound below 1% on the CRT route. This probability has no setup, opening or later fold variables. The two minors give a sufficient root-only test, with their failure charge already included in the table.

The 1% comparison is a research diagnostic. These are upper bounds for one joint event, without division by the probability of reaching L3. They leave arbitrary roots, propagation through the successful L3 draw, L4, and total honest completeness open. The earlier [0.6748% result](../freeimage/README.md) may be stronger for tagged roots meeting its additional image hypotheses and also covers lower ranks.

## What changed

* [Local density](rows.md#local-density-and-digit-count) charges for missing linear directions only before a selected test. Specifying enough digits of several rows is expensive even when every image can be recovered from the rest.
* [Nine-slot anchors](products.md#blocks-6-through-9) accommodate the cost of the unreduced response. An extra binary product is handled by exposing one uniform measurement before the anchor count.
* [The last 32 columns of the T1 map](products.md#removing-the-directions-unused-by-b1) are invisible to the next compression products. Restricting there removes at least twelve big dimensions from the space of possible observations. This pays for passing from a scalar column identity to a CRT identity.
* [Half outputs](products.md#four-final-outputs) avoid a large single-factor exception. Their separate uniform distributions suffice for the probability bound even when the halves are dependent.

## Two related examples

The [generator](example.py) starts with a constant row $u$ of 2,560 ones. Construct 1,002 indicator vectors $v_i$ with disjoint nonempty supports, each containing a late column. The first 120 cover the two sets of diagonal columns. Each of their 66 early positions has a second, late copy outside the tested squares. Use unused late columns for the rest. Leave at least one late column unmodified.

Take the 1,002 rows $u+v_i$, then $u$, then 21 rows $u+\sum_{i=t}^{1001}v_i$ for $0\le t<21$. Entries are one or two, so they are admitted base-128 digits. The 1,003 basis rows remain independent on the late columns, and every early column has a late copy. All 1,024 rows are distinct. The first extra row is the sum of the first 1,002 rows minus $1001u$. Every coefficient in this relation is nonzero. It determines any basis row from the others and that extra row. All remaining extra rows are themselves determined by the basis. The same relations apply on multiplying by the setup. In particular no image has positive residual rank given all others. The two-mask test pairs the corresponding perturbed row with $u$ at each step.

For the variant add the polynomial $X^{j+1}$ to **every** entry of column $0\le j<1408$. All entries are still admissible. Every pair difference and every row relation above is unchanged. The late columns include the vector of ones, so CRT repair is immediate. Over the base field all the late columns have only constant coefficients. The added terms are linearly independent modulo that span, giving scalar deficit 1,408.

At column zero the new multiplier is $1+X$. Change its setup entry by $X^{2047}$ and an unmodified all-one late entry by $1-X^{2047}$. The T0 change is zero in the ring. With $z$ the sum of the stride-32 masks, $\deg z\le2016$ when nonzero. The change to the ordinary product with the response is
$$
 (1+X)zX^{2047}-z(X^{2047}-1)=(1+X^{2048})z .
$$
Thus its high coefficients really change when $z\ne0$. See [liftA](PartialRank.lean). The [physical replay](history.log) reconstructs the scalar instance through the packed witness and four block 29 outputs, then evaluates this specific polynomial variation with the same mask draw. The general variant is established algebraically. The replay checks placement and identities on a fixed tape. It does not sample the rare event.

## Pricing two halves

Use the [fourth-power calculation](../shiftprice/joint.md#charging-an-exhausted-search) with eleven usable L1 blocks. The [early and late projections](rows.md#rank-tests) justify early multiplicity one or three. Keep the [296-image partition](../response/prices.md#the-spanning-class) and four separate groups for the last comparisons. With full outputs the [previous singleton calculation](../freeimage/README.md#numerical-calculation) applies directly.

With only half projections replace each of the 32 affected cell prices in columns 0–31. Write $a,b$ for the two logical half energies before packing. Each has 16 squares with weight one and 48 with weight two. The packed energy is $a+b$ by [energy](PartialRank.lean). Put $T$ equal to the integer tariff on $[0,14336]$. Use the average
$$
                (T(2a)+T(2b))/2 .
$$
The [scalar verifier](../slices/prices_full.py#L69) lower-bounds the required payment using the convex lower hull of $T$ applied to the **mean** energy in a column. Both halves together have the weight and mean of the original cell. Jensen's inequality on the hull, followed by its pointwise comparison with $T$, proves the same payment inequality. See [splitPrice](PartialRank.lean). There is no need to assume convexity of the rounded tariff itself.

For either half individually, its 64 uniform words may be compared with uniform radix-16 strings using the same upper density $\rho=q/(q-99\cdot1280)$. On that grid the generating polynomial for one half energy is
$$
 \left(\sum_{x=-8}^{7} t^{x^2}\right)^{16}
 \left(\sum_{y=-8}^{7} t^{2y^2}\right)^{48}.
$$
The [checker](estimate.py) computes its 7,169 coefficients by logarithmic differentiation and compares them with direct convolution. Their sum is $2^{256}$. Use the full price range on these halves, without a cutoff. The mean rounded up is 349,066,598. The other 2,368 cells retain their existing cutoff. On each half grid all eight planes are independent. Use their centered sum for that side of a singleton group. For the group use the average of the two sums. In the [reciprocal and sixth-moment argument](../rotloss/prices.md#bounding-the-dependent-product), apply convexity once more between the two sides, dropping unrelated restrictions only on the whole nonnegative polynomial. Its signed linear term is retained. Bound the fourth norm of each averaged tariff by the triangle inequality. This uses neither independence between halves nor independence from the numerator.

## Arithmetic and checks

All new failures in [the rank count](bounds.log) together cost less than $2^{-30}$ after first-passing transfer. These include the appropriate sufficient mask test when used, twelve rank estimates, five B0 tests, the response lists, six late outputs, the B1 rank estimate and four final outputs. The old clipped-cell, selection, search and opening reserves are kept. The [exact arithmetic](estimate.log) gives the following ceilings in parts per trillion. Totals use unrounded terms.

| Method | Fourth-power term | Reciprocal tail | Other costs | Total |
|---|---:|---:|---:|---:|
| Full, multiplicity one | 5,911,434,923 | 145,293,036 | 445,916 | 6,057,173,873 |
| Halves, multiplicity one | 5,967,987,656 | 179,978,195 | 445,612 | 6,148,411,462 |
| Halves, multiplicity three | 6,664,371,620 | 179,978,195 | 445,612 | 6,844,795,425 |

Run `bash partialrank/replay.sh` in the archive root. It checks the [14 Lean declarations](PartialRank.lean) and [axioms](axioms.log), position tests, integer exponents, the [small controls](controls.log), all 11,122,725 scalar inequalities and the [fixed reconstruction](history.log). With coarser moment bounds the controls give 0.6833% for full comparisons and 0.7152% for halves. The arithmetic also reproduces the prior 0.6748% under the earlier multiplicity and pricing choices. The 14 Lean declarations prove supporting results. The full probabilistic argument, the hypotheses connecting it to the schedule and the numerical integration remain outside Lean. ArkLib's library validation is separate.

I retain the [previous weighted assessment](../freeimage/README.md#reproduction-and-limits) of 89/100. The wider input conditions reduce the number of special cases, but the outstanding general early-rank estimate and the transport to L4 still carry most of the remaining uncertainty.

## IACR Graphify

The [snapshot records](graph.json) include the queries, claim identifiers, page links and PDF digests for eight checked papers. The following were useful guides to the proof choices. The quantitative Akita estimates are derived above.

* [The Geometry of Collusion Leakage in Inner-Product Functional Encryption, Corollary 2.4](https://eprint.iacr.org/2026/2404), [indexed page 5](http://192.168.1.112:8765/v1/papers/2026/2404/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=5). Counting a uniform linear observation through its fibers suggested comparing to a larger grid before any other observation.
* [Zero-knowledge IOPs Approaching Witness Length, Lemma 4.3](https://eprint.iacr.org/2024/816), [indexed page 30](http://192.168.1.112:8765/v1/papers/2024/816/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=30). Its restriction to whole-row queries suggested separating what is actually read from what could be revealed later.
* [Improved GGM Witness-Encryption Bypassing Rank Gap, Section 5.1](https://eprint.iacr.org/2026/2995), [indexed page 17](http://192.168.1.112:8765/v1/papers/2026/2995/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=17). The short-grid collision parameter suggested counting admissible projected digits once the span is fixed.
* [Fast Bounded-Independence Functions and Their Duals](https://eprint.iacr.org/2026/1182), [indexed page 12](http://192.168.1.112:8765/v1/papers/2026/1182/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=12). The local property perspective suggested testing only the few rows witnessing a failure. No code independence theorem is assumed for honest witnesses.
* [Maltese: Succinct Polynomial Commitment from Lattices](https://eprint.iacr.org/2026/2067), [indexed page 5](http://192.168.1.112:8765/v1/papers/2026/2067/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=5). Its tree norm check would require a different commitment argument. The present calculation only changes the analysis.
