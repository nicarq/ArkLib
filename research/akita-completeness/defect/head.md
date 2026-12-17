# When the surviving functional sees a digit carry

## Three ways to test an output row

Use the [fixed root, early anchor, five supports and strips](../planes/projection.md#experiment-and-notation). On a passing first proposal the selected early image $Y=T_1[r]$ is uniform over the big ring before observing the tape, except for [a mask event of mass at most $2^{-128}$](../fifteen/argument.md#root-conditions-that-suffice). This follows by fixing all masks except one, then using a short unit entry of $S_1[r]$ whenever the anchor response is nonzero.

Choose $W$ with [the earlier elimination calculation](elimination.md) and fix one test per row before the coins. If a bad output functional is active on row $a$, restrict its pullback to that row. Its other components disappear. Work first outside the exception where $y$ fails to vanish on $W$. For the probability calculation we use necessary conditions depending only on $Y$ and known data. We add the exception separately. In particular we never assert that $Y$ is uniform conditional on successful elimination or on the complete earlier observations.

An eligible big address avoids every active column of $M$ and the possible support of all five early $S_1$ rows. It then avoids the whole root, ordinary root-response and early T1 observation functions. Each address is divided into eight pieces of width 256, each containing two small polynomials of degree below 128.

**Direct.** Choose an eligible address $j\ge32$ in $H_a$. For the eight rows $128b+\lfloor j/11\rfloor$, group identical nonzero root digit rows. Require the indicator of each group in $W$. Every vector of B0 digit multipliers at this address then belongs to $W$ since identical raw images are encoded identically. The B0 contribution disappears. This is automatic for $W=F^8$. Apply the [one-address list bound with D0](../planes/paired.md#why-a-difference-removes-all-eight-b0-products), below $2^{-2051}$.

**Three full chunks.** A chunk with index $i$ uses pieces $11i,\ldots,11i+10$. Require these to lie in the strip, at eligible addresses at least 32. For each column of the eight rows $128b+\lfloor i/8\rfloor$, require each coefficient vector across $b$ to lie in $W$. This is a condition on the raw root matrix. It implies the same condition for the eight products with a common tape, by linearity and the common negacyclic reduction. Require three such distinct chunks. There are at least four complete chunks in 64 consecutive pieces before exclusions by [cleanCount](Defect.lean).

For each chosen chunk sum the eleven projected covector equalities with weights $8^\ell$. B0 disappears because the **recombined** multipliers lie in $W$. D0 reduces to an ordinary width-256 product with the raw opening. Its functional has 511 parameters. For the T2 term the same summation acts on pairs of packed width-128 polynomials. The current output functional is fixed across the whole strip, so these polynomials simply add with the same weights. They encode the corresponding radix-16 digits of $Y$.

**The boundary at $a=r=0$.** Require eligible addresses 28 through 37 and the same raw column condition for chunks 21 through 26. Require $S_1[1]=0$ from support, for example when no active root column meets that row after expansion to six slots. Pieces 224 through 287 encode $Y$. Take five complete chunks covering 231 through 285, then chunk 26. Its first two pieces, 286 and 287, also come from $Y$. Its other nine pieces make zero contributions to the T2 term because they are in the next image. This uses no hypothesis about a random cancellation. See [headPlacement](Defect.lean).

The first adaptive binary product still acts at pieces 231 through 255. Its multiplier is determined by at most $25\cdot256=6400$ bits. Union bound over all patterns before revealing the setup. Within one pattern it contributes a single functional with 255 parameters on ordinary width-128 products. All other adaptive terms have smaller support. Weighting by $8^\ell$ preserves the ordinary product for each of the two halves. D0 still contributes 511 parameters.

## A dimension bound for joint ordinary products

With both small CRT factors active, the candidate list for a fixed output functional is a linear image of at most $D$ scalar parameters, with $D=511$ in the clean case and $D=766$ at the boundary. A single active small factor restricts each consecutive pair of 64 coefficients in the pullback to $(x,\sigma x)$ for a common $\sigma^2=-1$ by [the small-ring pairing](../frequency/argument.md#how-many-patterns-can-cause-a-loss-of-output-rank).

The following argument halves the parameter cost **even when the two ordinary products are present together**. View the ordinary observations as a polynomial or a pair of polynomials. Let $A$ be the span of the observation vectors obtained by testing a single coefficient in the first half of each small input polynomial. Testing the corresponding coefficient in its second half multiplies every observation polynomial by $X^{64}$. The same shift applies to the width-256 product and to the width-128 product. These are ordinary products with all coefficients retained. The maximum shifted degree remains within the declared output in each case.

The complete observation span is $B=A+X^{64}A$. The paired condition forces the dual functional on $B$ to vanish on $(X^{64}-\sigma)A$. This subspace has dimension $\dim A$ by polynomial injectivity, and $\dim B\le2\dim A$. Therefore the paired list has dimension at most $\lfloor D/2\rfloor$, namely 255 or 383. [pairedMap, injectShift and pairedRank](Defect.lean) check the inclusion, injectivity and dimension inequality. This argument uses the common ordinary shift, and does not assume that two separate projections are paired before adding them.

## Atom bounds for the recombined small polynomials

The eight-digit radix-16 encoding is injective on each of the 2,048 uniform words of $Y$. Thus we may count on a grid of independent digits in $[-8,7]$ and multiply probabilities by $(2^{32}/q)^{2048}$. This is a density comparison. The actual digits need not be independent.

For a complete chunk each logical coefficient has the form
$$
                 x=\sum_{\ell=0}^{10}8^\ell a_\ell,\qquad -8\le a_\ell\le7 .
$$
Here the digit radix is 16 and the mixing weight is eight. Fixing the eleven binary choices $\lfloor a_\ell/8\rfloor$ leaves one possible digit tuple for each residue modulo $8^{11}$ by successive recovery of the low digit. The integer interval of possible $x$ has width $15(8^{11}-1)/7<5q$. Each particular field value has at most five lifts and thus probability at most $5\cdot2^{-33}$. [elevenAtom](Defect.lean) proves the preimage count directly for finite sets of tuples.

The extra partial chunk at the boundary has values $a_0+8a_1$. Each has probability at most $2^{-7}$ because the first digit has at most two choices at a fixed residue modulo eight. Differences are bounded by 135. For $\sigma^2=-1$, a field value $u+\sigma v$ uniquely determines two such mixed values since $2\cdot135^2<q$. See [shortMix and pairDecode](Defect.lean).

For a fixed functional active in both small factors, the pullback maps each small polynomial invertibly to its dual coefficients. Undo this map and the invertible linear packing. There are 256 independent grid coordinates per chunk. With one active factor use the [packed-pair transformation](../frequency/argument.md#how-many-patterns-can-cause-a-loss-of-output-rank). It gives 128 independent pairs of disjoint logical coordinates per chunk. For a complete chunk bound the mass of a pair projection by $5\cdot2^{-33}$ by fixing one member. For the partial chunk use injectivity to obtain $2^{-14}$. The disjointness is on the enlarged digit grid. It also holds between chunks, which use disjoint pieces of $Y$.

## Probability transfer

Take $(m,u)=(3,0)$ for three full chunks or $(5,1)$ for the boundary. Write $D=511+255u$, $A_*=5\cdot2^{-33}$. A union over the nonzero output functionals and candidate lists gives
$$
 \left(\frac{2^{32}}q\right)^{2048}
 2^{6400u}\left(
 q^{128+D} A_*^{256m}2^{-1792u}
 +2q^{64+\lfloor D/2\rfloor} A_*^{128m}2^{-1792u}
 \right).
$$
This is below $2^{-1571}$ or $2^{-720}$ respectively by [integer and rational checks](bounds.py). In particular the two extra pieces at the boundary matter in the one-factor calculation. Any successful full set of row tests costs at most $10\cdot2^{-720}$.

Let $B_*$ bound all elimination failures before selection. Under the stated tests the extra charge before comparing first-passing draws is
$$
                 u_* = B_*+2^{-128}+10\cdot2^{-720}.
$$
No factor multiplies $B_*$ by ten because the same subspace serves every output. Surjectivity gives a uniform ten-tuple on the fully observed fibers outside the bad event. Applying [the same block moment, first-passing comparison and previous image tail](../fifteen/argument.md#cost-at-the-original-parameters) gives
$$
       \Pr[J\land E_{136}>5958000]
       \le 2^{-90}+1.009(2^{-95}+u_*).
$$
The probability is joint with reaching L3. The [cost checks](bounds.log) retain the earlier general and special allowances including the other residual terms. None of the arguments changes how a proof is formed or what the verifier reads.
