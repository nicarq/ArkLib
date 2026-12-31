# A first-moment floor on the original measure

Taking the expectation of a one-trial rejection certificate **before**
applying the L3 retry or retained-bill function cannot reach the target
by the current direct tables. For the request below the expectation of
the clipped direct price exceeds **2⁻¹²**. The clipped convex six-site
price exceeds **2⁻⁷ in expectation**, even with arbitrary allowed shifts.
These are lower bounds on the costs of two upper bounds. They give no
lower bound on one-trial rejection, shortfall or exhaustion.

## A request with one active native row

Set f[2048·(j/5)] = 1 for j in {0,45,90,130,175,215,260,300}.
All other coefficients and the ordinary query are zero.
[Stock.native](../../StockSource.lean) gives a unit in each indicated
slot of block zero. The root response has the same expanded mask in
those eight slots and zeros elsewhere. Each mask has 31 signed ones
and 10 signed twos. All root draws pass, and these small letters use
only their first radix-eight plane.

For each t=0,…,7 the 256 slots starting at 256t in X₁ contain exactly
one copy at 6j−256t. These slots are entirely in the response prefix.
The T₁ product for row t is one degree-2048 uniform setup entry times
the expanded mask. The latter is a unit by the short-entry argument in
[the marginal comparison](../../universal/marginal.md). Explicitly,
modulo the prime q=2³²−99 the order of q modulo 4096 is 1024. Thus
X²⁰⁴⁸+1 splits into the two irreducibles X¹⁰²⁴±√(−1). Vanishing on
either would force each pair of coefficients a,b to satisfy a²+b²=0
modulo q. Their magnitudes are ≤2, so both would vanish, impossible.
This proves marginal uniformity conditional on the first root mask.
It uses no independence among the eight products or the later folds.

By [Stock.image_one](../../CellOrigin.lean) these eight products fill
cells 15808 through 16831 in X₂, covering every raw source exactly
once. By [the donor count](donors.md) all but at most 24 sources have a
qualifying cell except on mass below 2⁻¹⁵⁵. Here only the eight ordinary
groups of 128 are needed. Passing at L1 depends on the setup, so count
the exception before L1 selection and intersect with reach. By
[first_admission](../../EarlyAdmission.lean) even using only the first
L1 attempt leaves good mass at least 1−1.5·10⁻⁹−2⁻¹⁵⁵. With retries
the bound is 1−2⁻¹⁴⁹−2⁻¹⁵⁵. Both exceed .9999.

## Clipping still costs too much

Each source c supplies a low cell to column 3c mod 512. Choose any 488
columns with both sources qualified, before drawing L2. At every site
the expected low square, extended periodically, is at least

    21.5 − .5/25 − 42/5000 = 21.4716.

Indeed the parity character has magnitude ≤1/25 and the other fourteen
nonconstant coefficients contribute at most 42/5000 in total by the
single-site test. The low energies have weight 448 per column. Dropping
failed L2 draws costs at most 28672·.0047198061 by
[second_admission](../../EarlyAdmission.lean). Thus the expected
retained low energy alone exceeds 9483 per chosen column.

In billionths, for every integer energy e from 0 to 172032, both direct
tables clipped at 10⁹ dominate 29.6(e−650). Both **unrounded** convex
tables clipped at 10⁹ dominate 1054(e−650). [floor.py](floor.py)
checks the raw values and subtracts a whole unit from the rounded
majorants. All actual energies and all six-site energies are in range.
For grouped prices the weighted mean of the two low squares times
224 equals their true low energy for each draw. Clipping a mean from
above at 1 dominates the mean of individually clipped prices. Omitted
columns and nonresponse energies are nonnegative.

Consequently the mean at reach with zero on failure is bounded below by

    .9999 · (488/512) · (s/10⁹) · (9483−650)

with s=29.6 or 1054. The L2 first-success multiplier is at least one.
The lower bound survives clipping the resulting expectation at one too.
[SixSite.clipped_lower and price_floor](../SixSite.lean) verify the
mean inequalities with the unrounded energy estimate, conditional on
their pointwise and mass premises. The input construction, donor estimate,
stock interpretation and table enumeration are written and numerical.

This obstruction concerns the route that charges a whole one-trial price
as an upper bound on exhaustion or the bill. The bill as a function of
rejection q is max(q⁴⁰⁹⁶,40q−39). Applying it **per output** before
taking the average can have vastly smaller cost. Applying it to the
mean would give the wrong Jensen direction for an upper bound.
