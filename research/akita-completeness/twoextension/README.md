# Lane rank two suffices for repeated rows

Fix an admitted input with the same nonzero row at all 1,024 root
row positions and any ordinary query, both chosen before the shared
ideal setup and honest proposals. Let the 2,560 digit columns of
that row have period p, truncated at the end. Require the
[original lane rank](../fiveactive/sources.md#the-root-test) to be
at least **two**. This is the smaller of the two dimensions of the
listed lane spans modulo 19. It is separate from the root matrix
rank, which is one here, and from ranks of the 36 individual
image positions.

With the [same 73,231-byte schedule](../refs/schedule-catalog.tsv#L94),
the following bounds cover every such fixed input and query. Write
$D_*=10^9\mathbb E[1_{R_2}D]$ for the [original response
charge](../residualrank/response.md) and $H_3$ for the joint event
of reaching L3 and exhausting all 4,096 coefficient proposals.

| Digit-column periods | $D_*$ at most | $\Pr[H_3]$ at most |
|---|---:|---:|
| 1–10, 12, 14, 16, 18, 20, 24, 28, 32 | 272,016 | 0.003964706 |
| 36, 40 | 275,445 | 0.003967651 |

No additional high-digit condition, successful opening projection
or determinant test is imposed on the request. The proof prices the
incidence of failed opening directions. It leaves the protocol,
selection, shared points, proof size and retry limits unchanged.
The estimate concerns one stage in the honest ideal experiment.
It does not settle arbitrary rank-zero or rank-one lane lists.

## How the rank loss is paid

Use the same [periodic sources and opening placements](../fiveactive/sources.md)
as for the separate-pair price. The remaining openings occupy
columns 96–111. A Boolean specialization of the first partial shows
that a constant nonzero column would force a base-field value to
lie outside the base field. This [constant-column argument](opening.md#constant-columns-need-no-zero-slot)
uses no zero-slot hypothesis.

For each primitive relation of at most four coordinates, retain
two basis directions on the even logical entries. Two independent
lanes then give four tests on the L0 mask sum. At a given physical
parity the sparse directions split into two sets of 32 coefficients,
called axes. In the [nonquadratic case](directions.md#consequences-across-the-two-factors)
only one parity can lose rank on an entire axis. When both axes are
used, at most 40 choices of a pair of field directions can lose rank.
Each choice fixes a required position on the larger axis after the
smaller one has been specified. The [weighted incidence](opening.md#the-weighted-counts)
pays for that position. The quadratic case can lose two dimensions
but permits only four pairs of directions.

For separate pairs and general earlier support the ordinary response
price is 187,483 ppb. The added price is at most 84,533 ppb, including
the point and Fourier fees. The proof uses the
[conditional price bounds](../fewlanes/pricing.md) at fixed
prospective L0 masks on the retained raw mass. Exceptional events
on the masks themselves retain their unconditional charges.

## Prices before applying split-image changes

The numbers in this table are in parts per billion under the 39
whole-group comparisons. The direct exhaustion bound is an alternative
to the joint bound from the reserve. It already includes the response.
The earlier even condition requires every nonzero power in each digit
polynomial to have residue below 16 modulo 32. The three-template
condition is the [stronger early comparison](../fiveactive/moments.md#local-projections),
available in particular for period one with some coefficient nonzero
modulo three.

| Early comparison | Earlier support | Response | Direct exhaustion |
|---|---|---:|---:|
| Separate pairs | General | 272,016 | 4,317,553 |
| Separate pairs | Even | 220,977 | 3,953,253 |
| Three templates | General | 110,456 | 3,118,094 |
| Three templates | Even | 101,173 | 2,851,112 |

The stronger quadratic line of the argument gives 221,172 ppb for
the separate-pair general response whenever the two globally chosen
lanes have a quadratic ratio in both fields. If the original rank is
at least 3, 5 or 7, the [odd-rank improvement](../fewlanes/pricing.md#the-previous-rank-test-also-improves)
instead gives full coefficient-span dimension at least 4, 6 or 8. The new constant-column
and moment bounds then give 215,527, 187,610 or 187,529 ppb for that
same response price. See [the complete table](prices_two.log).

## Image comparisons and the joint bound

Use the [first 280 images](../signedcopies/body.md),
[block 15](../signedcopies/point15.md) and the last-block
[residue](../signedcopies/tail29.md) or [cyclic](../cyclic29/README.md)
comparison, as in [the original twenty-period application](../splitprice/README.md#repeated-rows-at-all-twenty-periods).
The original source proof uses just one surviving lane for the early
pair witness. The 39-group image argument applies on the common
retained submeasure at each fixed passing L0 mask. Keep the
$5\cdot10^{-12}$ selected image exception allocation, including the
weak-block source and zero-half omissions in
[the earlier calculation](../fiveactive/README.md#combining-with-the-300-images).
The separate opening exceptions fit the existing $2^{-39}$ allocation.

For the first eighteen periods add the current baseline 3,692,690
to the whole response R. For 36 and 40 there is one split output.
All new opening corrections use only columns 96 through 111, with
the old sorted factors or deterministic maxima, so
[the split reuse comparison](../splitprice/README.md#reusing-response-estimates)
applies. The separate $D_*$ bound is
$\lceil1.010414R+240+356\rceil$. The joint bound in ppb is
$3695278+R+1+356$. The response estimate used inside the latter
bound has its own guard, explaining the different use of R.
[combine.py](combine.py) checks these substitutions and the actual
1,920 early cell placements. The [recorded totals](combine.log)
also cover the other three profiles when available.

## Signed inputs

Use the [same signs on the 1,024 rows](../signedcopies/rows.md)
as in the signed response calculation, with any sign period dividing
16 and column period among 1–10, 12, 14, 16, 18, 20 and 32.
Require an admitted table whose common digit row before signing has
lane rank at least two. The same proof of constant columns uses a
complete early row, which survives the sign change of the masks.
The test of each sparse direction is on the same common mask sum.
The ten-template loss here is bounded by $2^{-504}$.
The [four-split prices](../splitprice/README.md#reusing-response-estimates)
therefore give these results at every fixed ordinary query.

| Lane rank at least | Whole reference R | $D_*$ at most | $\Pr[H_3]$ at most |
|---:|---:|---:|---:|
| 2 | 272,016 | 285,111 | 0.003976533 |
| 3 | 215,527 | 226,322 | 0.003920044 |
| 5 | 187,610 | 197,268 | 0.003892127 |
| 7 | 187,529 | 197,184 | 0.003892046 |

The [additional determinant certificate](../fewlanes/rank_two.md)
also admits the rank-three price when the original lane rank is two.
The same inequalities use $\lceil1.040720 R\rceil+580+1438$
for the response and $3703077+R+2+1438$ for joint exhaustion in ppb.
No later test selects a sign pattern.

## Replay

Run `bash run.sh` with Python 3.11 or later and Lean 4.36.0 with
Mathlib. The [Lean file](LanePair.lean) checks five algebraic steps.
`AkitaLanes.conjugate` gives the conjugate identity after clearing
denominators, `pullback` uses the two fractional-linear equations,
and `determinant` gives the quadratic constraint. The other two
declarations concern the additional determinant certificate.
The [axiom report](axioms.log) covers those five statements.
The rank counting, probabilities and pricing use the written argument
and finite checks. The parent directory
is the research source root by default. SRC and FEW can override
that root and the location of the fewlanes calculation. The script
rebuilds the tariff, verifies the two independent normal counts,
checks the field identities and reconstructs the prices. The
[controls](controls_two.log) include rank-three loss on either
parity and an actual rank-two test on a two-coordinate direction.
These are checks on necessary conditions for a deficient opening.
They do not assert that the original opening fails on those inputs.
The probabilistic argument is written in [directions.md](directions.md)
and [opening.md](opening.md).
