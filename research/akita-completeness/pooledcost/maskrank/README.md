# Four low images by changing the first mask positions

Fix any admitted request and ordinary query under the original [honest proposal law](../../historymass/README.md#experiment), including the same setup entries at every repeat. The [direct plan](../../refs/schedule-catalog.tsv#L94) uses 73,231 bytes. Assume that all 1,024 native rows are active and deleting columns 0 through 639 lowers the sum of the two ranks by at most two. No test on the early readout rank or on realized energies is imposed.

For each of targets 0–3 of block 29 and either consecutive half of its 128 scalar outputs, let $C_a$ be an arbitrary nonconstant additive character of that half. On the raw law fix the [pre-mask transcript](comparison.md#the-affine-fiber) and the independent point. A common indicator I satisfies
$$
 |\mathbb E[I C_a]|\le\eta(p_a),\qquad
 \sum_{a=0}^3\eta(p_a)\le .000000489252 .
$$
Here $p_a$ is the supported dimension defined in the comparison, known from the transcript. The expectation includes the remaining setup and the fresh masks. On the original selected reached law, excluding $I=0$ costs at most **.000000441473** in probability. These estimates apply before any further selection inside the average. The outputs need not be independent. There is no assertion here about the total probability of exhaustion.

## Proof and checks

* [The coupling](comparison.md) keeps the setup and most of the masks unchanged, then estimates the remaining Fourier character by a list of possible response differences. The only pair needed is a mathematical second moment on an unselected draw.
* [Reversing the ordinary quotient](rank.md) turns the first mask positions into simultaneous triangular rank bounds, even on the actual constrained setup. The total rank loss of that constraint is paid once for several maps.
* [The prefix estimate](masks.md) uses the exact incomplete colex interval, a parity test and an upper bound uniform over submodules chosen from the observations. [The digit calculation](slots.md) pays for dependence of the highest digit on the lower digits within one label. Independence of the 42 labels is unnecessary.

[MaskRestriction](../pool/modules/MaskRestriction.lean) verifies the rank identities and codimension inequalities. [MaskSample](../pool/modules/MaskSample.lean) checks the list size under the fiber and digit assumptions, the product lower bound from sequential draws, the exception estimate and the binary covariance inequality. The placement, truncation, character reduction and probabilistic identification of these hypotheses are written arguments. [mask_atoms.py](mask_atoms.py) checks the seventeen probability bounds and [response_rank.py](response_rank.py) checks every allowed width and the combined errors. Run `bash pooledcost/check.sh --kernel` from the research root.
