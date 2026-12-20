# The thirteen-block comparison for almost all canonical tables

Give equal weight to all assignments of the $2^{30}$ canonical field words of the [unchanged 73,231-byte plan](../refs/schedule-catalog.tsv#L94). There is a set of fraction below $2^{-147721}$ outside which **every admitted table**, fixed before the honest experiment, has for **every ordinary query**
$$
 \boxed{\mathbb E[1_{R_2}D]\le633\cdot10^{-9},
              \qquad\Pr[H_3]\le0.002789883 .}
$$
The exhaustion estimate includes the response. The first inequality uses the [original pooled response](../residualrank/response.md). These are fixed-input probability bounds from [the thirteen-block calculation](../fullcost/README.md), with its ideal shared setup and existing stops and retry limits. The exceptional fraction is relative to the ambient table count. A structured application can put its whole mass on that set. No randomness in the input is needed after the table has passed the sufficient tests.

Here is a second statement about the **tests**. Outside fraction $2^{-16713}$, the early rank and opening witnesses below hold for every passing L0 mask tuple simultaneously, at every ordinary query. The smaller exceptional fraction in the probability result allows a rare failed test on the prospective mask. Its probability is paid once under early selection. Neither statement gives a guarantee on every realized tape.

## The tail and the opening witnesses

Use [the tail pivot count](../maskrank/counting.md#experiment-and-sets-of-coordinates) with $u=2048$. Columns 1,410 through 2,559 already have rank 1,024 in both large factors except on fraction
$$
        2^{11}(128^{920}17^{103}/q^{230})^{2048}<2^{-1000000}.
$$
Thus [input conditions 1 and 2](../fullcost/inputs.md#conditions-before-selecting-a-proposal) hold. Use [the two difference spans](README.md) for the witnesses in condition 4. For all masks use their $2^{-16714}$ exception. For the prospective statement use $2^{-147722}$, allowing a joint mass of pass and failure at most $2^{-64}$ for each remaining table. It remains to add five opening rows to the rank test in condition 3. The following count replaces the 60-row part of that test. All sets are counted separately before taking their union.

## The five E0 rows

Fix any ordinary query. There are at most $q^{120}$ choices even when allowing all 30 coordinates to range over the degree-four extension K. For root row i its E0 partial contains 64 extension values. At position j the value has the form
$$
       \sum_{x<512}\sum_{a<32} w_x v_a f_{i,x,32j+a}.
$$
Here $w,v$ are the two multilinear evaluation tables. Each sums to one. This is [the carrier split and contraction](../refs/akita.txt#L2521), equations (56)–(58), also used in [the coefficient-packing check](../independent/sources/akita-cpu-backend/src/arithmetic/coefficient_packing_fold_tests.rs#L132). At least one product $w_xv_a$ is nonzero. For each j varying just its field word at that address gives q distinct extension values. The chosen words are disjoint over i and j. Thus a prescribed partial has probability at most $q^{-64}$ under the table count, independently for different i. Surjectivity onto $K^{64}$ is unnecessary.

The 256 base coordinates of each partial give eleven radix-eight planes. Eight planes fit in one 2,048-coefficient slot. E0 occupies S1 rows 60 through 64 and the first 128 slots of row 65. In row $60+r$, $0\le r<5$, keep only partials with all eleven planes in that row. Their counts $n_r$ are $186,185,185,185,185$. Hold other root rows fixed, so the earlier opening rows are fixed. If this opening row belongs to their span in one large factor, at most r projected pivot slots determine it. Each such slot costs at most $8^{2048}$ choices. Its projection identifies the short digits by the [two-square test](../retained/argument.md#scope). All retained partials are therefore determined. The union for both signs and all points costs at most
$$
        2q^{120}\sum_{r=0}^4 8^{2048r}q^{-64 n_r}<2^{-350000}.
$$

## Counting the remaining 60 rows

At a fixed point and mask tuple, use the [complete response columns](README.md#early-rank) of S1 row r. Let p and t count the retained lower and top columns. When exposing the response rows in order, include all five E0 rows in the preceding span. Its dimension is at most $r+5$. Use the four free root rows with indices 1,020 through 1,023. The first five E0 rows use only indices through 930. Thus the four rows can still vary on at most nine selected raw positions each, without changing the five opening rows. They also leave every earlier response row fixed on passing completions. There are at most
$$
                           8^{2048(r+5)}
$$
projected values to consider in a dependence. Each determines all retained raw responses on a pass. Compute the following atom bound without conditioning on that pass.

Enlarge just these words to the 32-bit grid, at density at most $(2^{32}/q)^{4\cdot9\cdot2048}<2$. For one retained column put $m=128$ for a lower plane and $m=16$ for a top plane. Work modulo $2m$. The four independent inputs are uniform on products of intervals of length m. For the top columns this is conditional on all lower digits and the intervals can be translated. Each mask acts invertibly modulo $2m$ by [the odd-mask property](README.md#digits-of-one-proposed-response).

For a scalar or vector law $u$ on a finite abelian group, put
$$
 C_{uv}(z)=\sum_x u(x)v(x+z),\qquad A(u)=\sum_z C_{uu}(z)^2.
$$
The chance of any given sum of four independent draws, each with $A\le r$, is at most $r$. To see this, reflect the first and fourth laws and translate the latter by the target. The chance is then $\sum_z C_{uv}(z)C_{wd}(z)$ for the resulting laws. An affine change of coordinates by a group automorphism and translation preserves $A$. Also
$$
 \sum_z C_{uv}(z)^2=\sum_t C_{uu}(t) C_{vv}(t)\le (A(u)+A(v))/2.
$$
The equality follows by grouping the two summation inputs by their difference t. A second use of $2ab\le a^2+b^2$ proves the claim. For a product law, $A$ is the product of the scalar values. Lean checks these statements in [FourIntervals.lean](FourIntervals.lean), in particular `AkitaIntervals.sumAtom`, `affine` and `product`. Here the masks are automorphisms and the top-plane shifts are translations. It suffices to calculate $A$ for one length-m interval and take its 2,048th power.

The scalar value is the chance that two independent differences agree. The counts are $1,2,\ldots,m,\ldots,2,1$, with distinct differences modulo $2m$. This gives
$$
         \frac{2m^2+1}{3m^3}<\frac{1}{m\sqrt 2}.
$$
The lower planes of the selected columns use independent grids. Conditional on all of them, the upper-plane bound is uniform over the translations. This gives at least $7.5p+4.5t$ bits per coefficient before pivot choices. The [integer check](augmented.py) gives
$$
            \min_r(15p+9t-6(r+5))=168.
$$
Consequently the union on any one mask tuple over both factors, 60 rows and every ordinary query has fraction at most
$$
                  f=240 q^{120}2^{-1024\cdot168}.
$$
Here the factor 240 includes the grid density. This count does not require earlier tests to have passed as additional conditioning on the free words.

There are $2^{131072}$ mask tuples. The all-tuple union $2^{131072} f$ is below $2^{-37112}$. Alternatively, average the probability of a passing tuple with a rank failure at **any** point over tables. Its mean is at most f, so the fraction where it exceeds $2^{-64}$ is at most $2^{64} f<2^{-168120}$. For each remaining table the two prospective losses together, including the earlier opening witnesses, cost at most $(251/250)2^{-63}<2^{-60}$ after transfer. The 88 late gains fit the separate $2^{-94}$ allowance. The [replay](augmented.log) adds the four table exceptions, giving the two stated fractions.

## A count with the other words held fixed

Use the local [65,536-word opening and early test](README.md#fixed-input-consequences-of-a-finite-count) on one root row. In every other row also free one predetermined coefficient of each of the last 230 polynomials. Keep every other word fixed arbitrarily. For the tail count take $u=1$ by holding all but one chosen coefficient per such polynomial fixed in the first row. For the local test hold the other rows fixed. These conditional bounds can each be averaged over the rest of the free entries. The combined fraction is at most
$$
              2^{11}\frac{128^{920}17^{103}}{q^{230}}+2^{-5220}<2^{-487}.
$$
Here the [split calculation](../fullcost/README.md#choosing-the-estimate) needs no E0 rank. Thus among these assignments of 300,826 field words, outside the stated fraction, every admitted table has the 45,182 ppb response bound and 0.003611069 joint exhaustion bound at every ordinary query. No claim about the frequencies of these words in an application is needed.

Run `bash check.sh` here for the two counts. The [original replay](check.log) covers the early and opening witnesses. The [additional replay](augmented.log) checks E0 placement, the four-fold collision, table sizes and unions. The [axiom audit](four_axioms.log) covers all seven Lean theorems. The placement and conditioning arguments remain written proofs.
