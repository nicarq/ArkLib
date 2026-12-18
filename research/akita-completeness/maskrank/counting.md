# Counting the tables that miss the early rank test

## Experiment and sets of coordinates

These are finite counts. We give each assignment of the free coordinates equal weight to compute its fraction. The prover is unchanged. A fixed structured witness can belong to the exceptional set regardless of its size.

Use the [direct 30-variable fp32 profile](../refs/schedule-catalog.tsv#L94). Write $F=\mathbb F_q$, $q=2^{32}-99$, and $R=F[X]/(X^{2048}+1)$. Arrange the $2^{30}$ words as 1,024 rows of 512 polynomials of length 2,048. The five balanced radix-128 planes of polynomial $h$ form columns $c=5h+d$ of the matrix $M$, $0\le d<5$. The [source centering rule](../independent/sources/akita-algebra/src/ring/cyclotomic/decomposition.rs#L19) uses symmetric centering since $35>32$. The [witness indexing rule](../independent/sources/akita-params/src/witness.rs#L363) puts digit $t$ of response $Z_c$ at $6c+t=256r+j$ in $E$. See the [schedule checks](count.py) and [forward enumeration](controls.py).

Consider two ways to count tables.

* **Local count.** In any one row $i_*$, take all 64 coefficients of a fixed residue modulo 32 in each of the 512 polynomials. In every other row, select one coefficient in each polynomial $282\le h<512$. Indices are chosen before counting. Vary just these $512\cdot64+1023\cdot230=268058$ entries. Fix all 1,073,473,766 others arbitrarily.
* **Whole count.** Vary all $2^{30}$ entries.

The fractions below are relative to the corresponding ambient coefficient tables. For every admitted table outside the stated exception and any allowed fixed query, use the [same experiment](../overlap/argument.md#statement-and-scope) with the ideal shared setup. No distribution on admitted inputs or inputs of any application follows from this choice of counting measure.

## The static hypotheses

The two factors of the [big ring](../retained/argument.md#scope) project coefficient pairs to $a+\eta b$, $\eta^2=-1$. Two equal projections of short pairs force $q$ to divide the sum of the squares of their differences. For digits in $[-64,63]$, $2\cdot127^2<q$, so each projection alone identifies the polynomial. This also works for response digits and for the L0 masks. Each mask is nonzero in both factors and thus acts invertibly by multiplication on $R$.

Restrict to $282\le h<512$, or columns $1410$ through $2559$. Use $u=1$ varied coefficient per polynomial in the local count, fixing the extra 63 in row $i_*$ for this estimate alone. Use $u=2048$ in the whole count. Fix one factor and expose the rows in order. If a new projected row belongs to the earlier span then at most 1,023 pivot columns, selected using that span alone, specify it. A pivot has at most $128^u$ choices in a lower plane and at most $17^u$ in a top plane. The top digit is in $[-8,8]$ by [topDigit](MaskRank.lean). There are 920 lower columns and 230 top columns. All projected columns together identify all $230u$ free inputs of the row.

Using [tailPivots and tailCost](MaskRank.lean), the fraction of dependent rows at this step is bounded by
$$
 (128^{920}17^{103}/q^{230})^u < 2^{-498u}.
$$
Summing over the rows and both factors costs $2^{11-498u}$. Outside this event the tail spans both full column spaces, all rows are active and the combined deficit is zero. The [required active column](../partialrank/rows.md#inputs-and-events) in $[43,170)$ can only be absent if all digits of position 9 vanish in every row. Its cost is at most $q^{-64}$ locally and $q^{-1024\cdot2048}$ globally. These are separate union bounds. We do not condition the following argument on any of these tests.

## The early rows on one prospective draw

Fix **any** tuple of L0 masks and let $Z_c=\sum_i C_i M_{i,c}$. For each of the two signs and each of the four sets
$$
 J_a=[16,256)\setminus[64a+14,64a+53)
$$
seek rank 60 for $E[:,J_a]$. This suffices for the [early rank conditions](../partialrank/rows.md#what-is-needed-of-the-early-rows), since $J_0\subset[32,256)$ and all required subsets of the 60 rows are then independent.

For each potential first failure at row $r$, keep the columns $c$ for which all six slots $6c+t$ occur in $256r+J_a$ and $30\lfloor c/5\rfloor\ge256r$. Let $p$ count retained lower columns and $t$ retained top columns. The corresponding raw positions $h$ number at most nine. Freeze everything else. In the local count freeze also every row other than $i_*$. Previous rows of $E$ are now fixed on passing completions by [previousRow](MaskRank.lean). Where a previous response already fails, there is nothing to count. Never condition the remaining words on the pass.

Let $w=64$ locally and $w=2048$ globally. Locally only one lane of $Z_c$ can vary, because multiplying by a stride-32 mask preserves residues modulo 32, including the wrap at 2,048. Digit extraction works independently within each word. Thus a pivot slot in the current projected row has at most $8^w$ choices, even when its raw position contributes additional digits beyond the retained columns. A dependent row lies in a fixed space of dimension at most $r$, so there are at most $8^{wr}$ possible projected rows. On the event of a pass, each such row specifies every retained $Z_c$. Projection identifies each short slot and the six digits recompose the true response.

For this test alone enlarge the free centered words to the grid $[-2^{31},2^{31})$. The density cost is at most
$$
 (2^{32}/q)^{9\cdot1024\cdot2048}<2,
$$
by Bernoulli's inequality. The [controls](controls.log) show why the same argument cannot use all 512 positions at once. We use the grid to bound the probability of a target tuple of **raw responses**. No grid-only word needs to be a legal input.

On this grid the four lower digits are jointly uniform since the centered interval has length $16\cdot128^4$ and every residue modulo $128^4$ has unique lower digits. Given the lower digits, each top digit is independently uniform on 16 consecutive integers. Their starting points can depend on the lower digits. First price the event on the retained lower columns. Conditional on **all** lower digits, the top-column bound is uniform over these starting points because the changes are translations. Multiply the bounds by iterated expectation. This avoids treating the top plane as independent of the others.

Locally a prescribed response determines the varied digit vector of row $i_*$ by invertibility of its mask. Hence a joint target costs at least $w(7p+4t)$ bits. Globally the following argument raises the cost to $w(11p+8t)$.

## All rows contributing independently

On a finite abelian group let $(f*g)(z)=\sum_x f(x)g(z-x)$ and $Df(z)=\sum_x f(x)f(x-z)$. For any balanced convolution of $2^n$ independently transformed copies of a common mass function $\mu$ by additive automorphisms, with $n\ge1$, each atom is at most $(D^n\mu)(0)$. Deterministic translations only move the queried point.

Indeed $2(f*g)(z)\le Df(0)+Dg(0)$ by summing the inequality $2ab\le a^2+b^2$. The difference operator commutes with additive automorphisms and $D(f*g)=Df*Dg$. Apply the inequality to both subtrees with $D\mu$ in place of $\mu$ and continue. At a leaf we evaluate the resulting function at the group identity, fixed by every automorphism. See [convolutionPeak, differenceConvolution, differenceMix and mixPeak](MaskRank.lean). A reused input or a singular map can violate the comparison, as [the controls](controls.py) illustrate.

Here $n=10$, the group is the additive group of $R$, and the automorphisms are the 1,024 mask multiplications. The common law before multiplication is a product of 2,048 uniform intervals of length $m=128$ or $16$ up to translation. The difference distribution is symmetric. By [distributionSelf and distributionDouble](MaskRank.lean) its tenth iterate is the law of the sum of 512 independent copies minus 512 further independent copies. This law factors by coefficient before applying any masks. Since $1024(m-1)<q$, the zero probability per word is exactly
$$
 \frac{[x^{512(m-1)}](1+x+\cdots+x^{m-1})^{1024}}{m^{1024}}.
$$
[Inclusion and exclusion](count.py) and a [logarithmic derivative recurrence](controls.py) give identical integers. The probabilities are below $2^{-11}$ for $m=128$ and $2^{-8}$ for $m=16$. The argument bounds every atom despite the different masks. It requires no independence of the output coefficients.

## Combining the counts

[Enumeration](count.log) gives minima $7p+4t-3r\ge25$ and $11p+8t-3r\ge149$ over the 240 choices of $(a,r)$. Thus for any fixed masks the fraction of tables with passing response and an early rank failure is bounded by
$$
 2\cdot480\cdot2^{-64\cdot25}\quad\text{or}\quad
 2\cdot480\cdot2^{-2048\cdot149},
$$
respectively. The factor two is the grid cost. The 480 terms include both signs.

Let $p_G(M)$ be the probability of passing the L0 response check and failing the early test on a prospective draw. Double count pairs of tables and mask tuples. Each table with $p_G(M)\ge 2^{-45}$ contributes at least a $2^{-45}$ fraction of the masks. By [acrossMasks](MaskRank.lean) with $t=2^{45}$ and cost $2^{1600}$ or $2^{305152}$, this bounds the exceptional fractions by $2^{-1500}$ locally and $2^{-305010}$ globally. The constant $960$ in the theorem is the grid and test count above.

Alternatively union over [all $2^{131072}$ mask tuples](../refs/stream.rs#L10) in the whole count. Use [anyMask](MaskRank.lean) with $B=2^{174010}$ and cost $2^{305152}$ for an exception at most $2^{-174010}$. This last conclusion assures rank on every passing tuple. The other parts of the L3 estimate still average over the ordinary honest experiment.

After adding the static exceptions, the three bounds are $2^{-486}$, $2^{-305000}$ and $2^{-174000}$. For example the local sum is below $2^{-487}+2^{-1500}+q^{-64}$. For a law with point masses at most $2^d/q^{268058}$ on the free entries conditional on any fixed exterior, the local bound scales to $2^{d-486}$ by summing over the same exceptional set. No such assumption on honest inputs is used or established.

The [earlier pricing calculation](../partialrank/bounds.py#L15) takes the larger of two early allowances, one above $2^{-45}$. The [budget check](controls.py) verifies that the new charge fits before first-passing transfer. Thus the [joint CRT ceiling](../partialrank/estimate.log) of 6,148,411,462 parts per trillion applies to each admitted nonexceptional table. This concerns a particular failure event at L3 only.
