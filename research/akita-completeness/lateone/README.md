# A single remaining T1 direction is covered

Take the same fixed root, ordinary query and [ideal shared tape](../reverse/README.md#tests-before-observing-the-target). In each of the 36 positions in blocks 23–28, suppose the sum of the two whole-product ranks is one after observing the local T0 labels and the active target entries. **No additional miss cost is needed in this case** beyond the [priced comparisons](../interiors/price.md). The proof uses both the final affine law and earlier observations of the same tape.

1. When at most five halves vary, use [the single-sign comparisons](../interiors/quotients.md#nonmonomial-triples-on-one-sign). Otherwise at least three interiors move, or two interiors and both endpoints.
2. Use [the frozen sign](rankone.md) to exclude high bands and either earlier interior rank below two. The [joint count](joint.md) requires eight or nine live rows. The [near-full ranks](nearfull.md) leave at least three earlier dependencies on each sign. These tests include the special case of two moving interiors. The nonmoving interiors admit a smaller exterior bound in that case.
3. [Transfer the projection tests](transfer.md) using the **actual frozen exterior rank**. A [basis alone](basis.md) cannot be the largest projection. The smaller moving ranks that the frozen inequality cannot test are excluded by [a separate count](gap.md). This also verifies the two endpoint tests for which the two T0 ranks might differ.

## If several directions on just one sign survive

The [extension to several anchors](multibasis.md) covers ranks $(s,0)$ and $(0,s)$ with $s\ge2$. The new tests put a basis of surviving interiors first. Stationary rows still use the smaller exterior dimension. Run `bash check_many.sh` after the single-direction checks.

## A high-band test when the other sign can still move

If one post-target sign has rank one and moves at least three interiors, [the exterior calculation](twosigns.md) and [the path estimate](paths.md#one-sign-suffices) require a low band. The path equations use monomial comparisons among two products whose labels can overlap. The [sequential argument](sequential.md) gives a second conclusion for high bands and supplies the local tests in [the fifteen-slot estimate](../projections/strips.md). The [top-plane count](topplane.md) also applies to the latter estimate.

Run `bash check.sh` in this directory and [the projection replays](../projections/README.md) separately. These are written arguments and finite arithmetic checks. For two surviving signs use [the high-band circuits](circuits.md), [the three-pair proof](threepair.md), [the smaller-sign test](smaller.md) and [the retained rank-two test](retained.md). The [two-sign index](../twolive/README.md) lists the additional replays and the cases that remain open.
