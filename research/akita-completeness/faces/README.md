# Free interiors and groups that use either sign

In the [six T1 windows](../reverse/README.md#tests-before-observing-the-target), suppose one interior product is free on **both** large field components. On the affine law after $z,U_K$, take its two retained halves together. For each group of other words, require freedom of the target on just **one** sign with this group held fixed. The sign may differ from group to group. With at most six groups this gives a mean absolute bias below $2^{-129}$ including the choice among the seven interiors and the signs. This is for one physical output and one fixed nonzero character with at most twelve scalar words.

For example, if only interiors vary and each varies on both signs, it is enough to have an interior with no partner parallel to it on both. Use each of the other six interiors as a group. One can first fix a set of whole rows and omit any further constants on that affine law. This test requires the target and its sections on the remaining direction space.

## Directions

Let $A$ be the direction space of the current affine law and $L:A\to T$ the target projection. Take $L$ onto. For each group $i$, suppose there is a linear shift $s_i:S\to A$ fixing that group with $L s_i=r_i$. The maps $r_i:S\to T$ may have proper images. The target contributes a function $f(Lx)$ including its offset. For a list of $d\ge1$ directions define
$$
 C(r_1,\ldots,r_d;f)=
 \mathbb E_{y,t_1,\ldots,t_d}
 (\Delta_{r_1t_1}\cdots\Delta_{r_dt_d}f)(y),
 \qquad \Delta_v f(y)=f(y)\overline{f(y+v)}.
$$
The basepoint is uniform in $T$ and the parameters independent uniform in $S$. The value is real and nonnegative. Averaging the last parameter and basepoint gives the mean square of the average on a translate of $\operatorname{im}r_d$, applied to the function after the preceding differences.

If $b$ is the conditional mean of the product of the target and the other unit phases, then
$$
 |b|^{2^d}\le C(r_1,\ldots,r_d;f).
$$
The [earlier differencing argument](../residualrank/cubes.md) removes one group at a time. Average a shift $s_i t_i$, apply Cauchy–Schwarz, expand and use Jensen for the remaining powers. The removed group's derivative is one and every other group retains its shifts. At the last group apply Cauchy–Schwarz to the smoothed function before expanding its square. Surjectivity of $L$ gives the uniform basepoint. [Directions.lean](Directions.lean) verifies this inequality. For $d\ge2$ an extra linear character also works. After the first difference it is a constant in the source and disappears in the absolute value.

## Coordinate choices

Use $N$ indices of an interior, with both siblings at every index. Here $T=F^N\times F^N$, $S=F^N$, and $F=\mathbb F_q$ with $q=2^{32}-99$. On each sign the sibling shifts have the form
$$
 r_i t=(t,\epsilon_i\sigma t),\qquad \epsilon_i\in\{1,-1\},\quad \sigma=983270775,\quad \sigma^2=-1.
$$
This follows by solving for the two halves from the two component evaluations. Every group only needs a shift of this form. Other coordinates of the interior can be an additional group if needed.

The target function is a product over $N$ indices, the factor at one index being $h_a(x) h_b(y)$ up to translations with $h_a(x)=\psi(a\cdot D(x))$ as in [the single-phase calculation](../monomial/spectrum.md). The moment factors over the indices. The full uniform basepoint removes **both** translations, even when they use the setup. This is why the second component must vary freely somewhere in the underlying space.

For a fixed sign pattern and a fixed index, the two coefficient octets are independent uniform on the original setup. Averaging the moment over them counts simultaneous zero alternating digit sums in the two coordinates. The first coordinate alone has the ordinary scalar cube law. Dropping the second equality bounds this mean by $B_d$ from [the two-face count](count.md). The moment is unchanged by permuting the directions, so the $2^d$ sign strings cost at most $d+1$ choices.

For an ordinary scalar target on $N$ words use $T=S=F^N$ and $r_i=1$. Its moment bound is the same. In both applications a group may be empty if the required shift remains available.

## Matched setup entries

All estimates above use the original tape, with the mean taken after the pointwise bound on each affine law. The [packing identities](../monomial/README.md#how-the-setup-enters) give either independent octets or independent pairs $a,\sigma' a$ with $(\sigma')^2=-1$. For matched octets the expectation of the product of their two moment factors equals the product of the expectations. To see this, expand the moment using the alternating sums. The integer coefficient of each digit in either sum is at most $15\cdot 2^{d-1}$ in absolute value. A relation
$$
 j+\sigma' k=0\quad\text{in }F
$$
then forces $j=k=0$, since $j^2+k^2\le2(15\cdot64)^2<q$ for $d\le7$. Thus orthogonality gives the same answer as for independent octets. This works simultaneously on all pairs, even if a pair is split between different target coordinates. The argument also works with independent scalar and two-word targets on disjoint positions.

For a family of $L_0$ such targets including the direction patterns, apply the bound on the $2^d$-th power on each chosen event. Drop its indicator only after the right side depends solely on the fixed target octets. Summing nonnegative moments and taking the root bounds the mean absolute bias by
$$
 (L_0 B_d^N)^{1/2^d}.
$$
In particular a whole free interior with six groups costs $L_0=7\cdot7$ at $N=1024$. This treatment does not assume the tape is uniform after selecting a target or passing a retry.

The conclusion changes the analysis of honest rejection only. It leaves all [proof parameters](../refs/schedule-catalog.tsv#L94) and the sampler unchanged. For interiors with just one moving sign use the [separate paired estimate](../paired/README.md), which allows an arbitrary sibling offset.

[The combined estimate](price.md) charges all these tests under the 36 actual weights. The [source notes](sources.md) record the local searches.

## Verification

Run `bash faces/check.sh` from the research directory with Lean 4.36.0, a C++17 compiler supporting unsigned 128-bit integers and Python 3 with NumPy. For a shorter replay, `bash faces/check.sh --from-counts` reads the stored histograms and skips their enumeration. Run `bash frequencies/check.sh` to reconstruct the spectrum used in the price. [The declarations](axioms.log) cover the finite directional inequality. The correspondence to the packing, the mixed character sum and the exact finite counts also use written arguments.
