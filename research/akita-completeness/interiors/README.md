# Correlated interior products

Use the [tests in the six windows](../reverse/README.md#tests-before-observing-the-target). The statement concerns rejection by an honest prover with the same ideal tape, fixed admitted input, ordinary query and 73,231-byte schedule. The upper bound in [the joint price](price.md) still has three unknown terms.

* [Slot equality](theorem.md) treats every positive-rank contraction with twice as many retained halves as whole directions, including all starting rank-eight cases. [Digit cubes](cubes.md) and [two-digit counts](wrap_bound.md) supply the small moments.
* [Choosing a contraction](quotients.md) reduces the remaining possibilities to one direction moving at least six halves, or two moving at least eight halves with three or more interiors. [Two-target estimates](ranks.md) use [the eighth moment](../eighth/README.md). [The joint endpoint calculation](two.md) treats the two-interior case.
* [Starting ranks](starting.md) covers every starting rank of at least five without the eighth moment. [Rank zero](../projections/README.md), [rank one](../lateone/README.md) and [several directions on one sign](../lateone/multibasis.md) use earlier observations of the shared setup. A rank-one contraction of a higher starting rank still needs a comparison because holding more products changes the available information.
* With [two surviving signs](../twolive/README.md) the remaining cases are confined to low bands. The ranks must be $(1,1)$, $(2,1)$ or $(2,2)$ up to exchange. Each earlier interior rank must exceed the corresponding surviving rank.

Run `bash check.sh` in this directory with Python 3, NumPy and a C++17 compiler. The script checks the arithmetic, small-field cases, both histogram calculations and the joint price. The eighth-order, [scalar pair](../jointline/blocks.md) and [phase modulation](../modulation/one.md) calculations have their own replays. These are written proofs with finite tests.
