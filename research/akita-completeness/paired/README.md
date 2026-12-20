# Variation on one component of an interior product

The [previous group test](../residualrank/cubes.md) can now use a single component of an interior product. It covers, for example, two interior products that depend on the same free component by a nonmonomial ratio, even if both endpoints are fixed. The other component can specify an arbitrary offset. The result concerns [honest rejection on the original setup](../historymass/README.md#experiment). Neither the sampler nor the [73,231-byte planning profile](../refs/schedule-catalog.tsv#L94) changes.

## The test

Work on one of the [36 residual positions](../residualrank/README.md) after observing the local T0 values and the active target multipliers. Use the uniform affine law, before early selection. Fix one large component, varying the other. The two halves of an interior product are then $x,\sigma x+b$, with $x$ a vector of 1,024 scalar words, $\sigma^2=-1$, and arbitrary $b$. This follows by solving for the low and high coefficients from the two component evaluations. Constant scalings of the free component have been absorbed into $x$.

Target both words of each of $N$ matched positions. Partition all other words into at most $d$ groups. For each group separately, require a linear section that varies the $N$ low words freely while fixing that group. The directions may depend on earlier observations. They must be determined before the averaging on that fiber. A variation on one sign suffices for every section. One can further restrict the directions and take parallel affine cosets, with the same surjections on all cosets. An extra additive character on the affine source is allowed.

| Low positions | $N$ | $d$ | Number of choices included | Mean absolute bias below |
|---|---:|---:|---:|---:|
| One of the two classes of indices modulo $2m$, for $m=1,2,4,\ldots,512$ | 512 | 4 | 280 | $2^{-138}$ |
| All positions | 1,024 | 5 | 14 | $2^{-148}$ |

The first class has residues less than $m$, the second the other residues. The counts include seven possible interior rows and both choices of sign. A fixed index family of the same size works as well. Each bound applies to a fixed physical output and fixed nonzero character on up to twelve words, with zero contribution where the test is unused. The offset, the partition and the sections incur no additional factor.

**Two dependent interiors.** Suppose that on a line over one large component the only varying products are interiors with values $x$ and $\lambda x+c$ on that component. If $\lambda$ has at least two terms, apply the [dyadic split](../residualrank/split.md#every-nonzero-endpoint-increment) and choose the first 512 positions of the split output. In the first row, put both words corresponding to each input coordinate in its assigned group, following the input permutation. Either of those two groups can be held fixed while the target varies. In the second row group all remaining positions together, using invertibility to vary the target while those stay fixed. This uses three groups. The same proof allows one more group with its own section. A monomial ratio requires a different argument.

## Why the two halves can be kept together

Let $q=2^{32}-99$, $Q=2^{32}$ and $\sigma=\pm983270775$ in $F=\mathbb F_q$. Write $h_a(y)=\psi(a\cdot D(y))$ for the digit phase of a field word, using any fixed nontrivial character of $F$. The eight digits $D$ can be taken as the ordinary digits of $99+y$ on $0\le y<q$, by the [canonical interval](../excess/argument.md#the-digit-spectrum). Input translations and digit constants can be absorbed into the basepoint and offset, up to a constant phase.

For a matched pair use
$$
 H(x)=h_a(x)h_b(\sigma x+c).
$$
We give a bound on $M_d(H)$, the $2^d$-th power of the uniformity norm, which reads **only $a$** and holds for every $b,c$. Its mean over uniform $a$ is at most $B_d$ from [the exact computation](paired.log).

The [group proof](../residualrank/Derivative.lean) gives the $2^d$-th power of the absolute conditional bias at most the product of the scalar moments. Use empty groups to pad to $d$ if necessary. For an added linear phase, use the first removal step of that proof. Its derivative is constant in the source and drops out of the absolute value, as in [character_diff](Translates.lean). There are at least two steps. The remaining proof is unchanged.

For a fixed target the low octets are independent uniform within either logical side on the original tape, by the [packing calculation](../affine/argument.md#one-exceptional-event-for-all-these-spaces). No independence of the high octets or offsets is needed. Apply Cauchy–Schwarz across the sides to the square root of the product of the pointwise bounds. Its expectation is at most $B_d^{N/2}$. The test indicator can be dropped after applying the bound. For $L$ possible targets, sum these bounds on the $2^{d-1}$-th powers, then take the root. The mean absolute bias is at most
$$
 \left(L B_d^{N/2}\right)^{1/2^{d-1}} .
$$
This is an unconditional mean for that character. It is not a bound on the maximum over characters at a given setup.

## Cost and verification

Use the [same coefficient-by-coefficient integration](../residualrank/README.md#charging-the-comparisons). Under the old reference weights and the early selection factor the extra cost of these tests is at most
$$
 1.003291\cdot 10\cdot 2^{94}(2^{-138}+2^{-148}) < 2^{-40}
$$
in probability units. The ten physical rows are charged separately. Only positions still lacking a comparison use the missed-position payment. These tests alone do not control all the dependent interiors or the raw response expectation.

The [finite proof](digits.md) explains how the common offset is handled. Run `bash paired/check.sh` from the research directory with Lean 4.36.0 and a Python interpreter with NumPy. [Lean](Translates.lean) verifies averaging on arbitrary translate lists, the perturbation inequality and the linear phase identity. [The audit](axioms.log) has 14 declarations using only the standard three axioms. [The integer replay](paired.py) checks both constants. [Independent controls](controls.log) compare the recursion to direct counts, verify the possible wraps and check the two vertex partitions. The digit argument, its correspondence with the layout and the integration over actual histories use written mathematics.
