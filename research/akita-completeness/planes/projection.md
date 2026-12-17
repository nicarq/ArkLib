# Looking only at the earlier images a product reads

## Experiment and notation

Use the [ideal paged setup and fixed input of the block 15 calculation](../fifteen/argument.md#result). The root and ordinary query are fixed independently of setup and coins. Start with one proposed draw at each earlier stage. Retain a joint L0 pass when using its digits. Upper bounds can drop other admission conditions on the way to L3. All root tests and the choices below are fixed before setup and before drawing masks. They need no prover action.

Write $q=2^{32}-99$ and $R= \mathbb F_q[X]/(X^{2048}+1)$. The root digit matrix is $M\in R^{1024\times2560}$ with active columns $A$. On the uniform paged tape $U$ the root images are $T_0=MU$. Choose an active column $k$ with $256r\le 6k\le6k+5<256(r+1)$ for some $r\in\{0,1,2,3\}$. The six base-eight digits of its integer L0 response $Z$ form the six entries of $S=S_1[r]$ at
$$
 C=(6k-256r,\ldots,6k+5-256r).
$$
Write $P_j$ for the possible support of early row $j$, namely the residues modulo 256 of $6v+i$ with $v\in A$, $0\le i<6$, $\lfloor(6v+i)/256\rfloor=j$. These rows are padded by zeros to length 2,560. In particular $S$ is supported in $P_r$. All five early multipliers are fixed before setup once the L0 masks are fixed.

For each output row $a=0,\ldots,9$, select a subset $J_a$ of the strip
$$
 H_a=\{64a+28+8r,\ldots,64a+35+8r\}.
$$
These addresses multiply the eight packed groups encoding the same $T_1[r]=SU$ in [the source of block 15](../fifteen/argument.md#the-two-raw-readouts). Each group recovers 256 raw field words. By [the ordinary product layout](../coincident/readouts.md#two-active-rows), the only earlier images used to specify the projected B0 multipliers on $J_a$ come from the set
$$
 I_a=\{i:M_{i,*}\ne0,\ \{11(i\bmod128),\ldots,11(i\bmod128)+10\}\cap J_a\ne\varnothing\}.
$$
Each such set has at most 16 rows. There are at most two residues modulo 128 and eight rows per residue. D0 uses fixed ordinary points and the root. Its multiplier is independent of the tape.

## The low digit test

Do this over each of the two CRT fields of $R$, of degree 1,024. Choose a set of rows $I$ containing $I_a$. One may use the same set for several strips. In the field take the span of $M[I,*]$, intersect with the space supported in $P_r$, then restrict to $C$. Let $V$ be the resulting subspace of six-tuples. Choose $h=6$ or $h=3$. In the latter case intersect $V$ further with the subspace whose last three slots vanish. This case requires paying once for [the chance that a high digit is used](counting.md#when-the-local-rank-is-five). Call the space after this operation $V_h$.

The test with $t=1$ or $2$ requires projection onto the **first $t$ slots** to be injective on $V_h$. An equivalent matrix test uses the columns $E$ outside $P_r$ together with slots $h$ through 5 of $C$ when $h<6$. Write $C_{<t}$ for the first $t$ slots. Check
$$
 \operatorname{rank} M[I,E\cup C]=\operatorname{rank} M[I,E\cup C_{<t}].
$$
Indeed both maps take a linear combination of the rows and restrict it to the indicated columns. Their kernels are nested and have equal dimension by this test. Apply [rankTest](Planes.lean) to the difference of two lifts. This gives exactly the stated injectivity, including when $V_h=0$.

If $S$ belongs to the span of $M[I,*]$ in this field and its last $6-h$ selected slots vanish, its projected digits lie in $V_h$. **On this bad event $Z$ is determined by its entire vector of residues modulo $8^t$.** Two such responses with equal residues have identical first $t$ balanced digits, hence identical projections of all six digits by the test. Each remaining projected digit polynomial uniquely identifies the original digit. For a difference of two such polynomials the coefficients lie between $-7$ and 7. Vanishing in a factor implies $a+i b=0$ for each coefficient pair a distance 1,024 apart, where $i^2=-1$. Thus $q$ divides $a^2+b^2\le98$, forcing both zero. Recombination gives the original response. See [shortPair, lowDigit, twoDigits and decodeTwo](Planes.lean). This argument allows a projected linear relation that mixes coefficients across the entire polynomial. It does not require a separate decoder at each coordinate.

Apply [the counting bounds](counting.md) to this necessary condition for each field and chosen $I$. A single set of rows for all outputs costs at most two tests. Using $I_a$ separately costs at most twenty. A larger span can only make the rank hypothesis harder. If a common $I$ test passes, exclusion from its span excludes membership in every smaller span. The probability calculation does not require independence between tests.

## Projecting before conditioning

Fix the proposed coins outside these exceptions. For an individual strip the raw $SU$ is uniform on $R$ conditional on **only** $T_0[I_a]$. Indeed in each CRT field its functional is outside the corresponding span. Hence it maps the kernel of $M[I_a,*]$ onto that field. Recombine the two variations and count the equal fibers. This gives conditional mass $q^{-256|J_a|}$ for each possible restricted raw readout.

The final ten-output rank test still uses all [earlier observations](../fifteen/argument.md#exposing-just-the-data-needed-by-this-block), including all of $T_0$. A nonzero bad pullback has some active row $a$. Project to $J_a$ so the other nine rows disappear. Bound the projected earlier space by projecting every observation separately. Its whole-product part is now simply the projection of the rows of the $T_0$ and five $T_1$ observation maps. Those functionals depend only on the fixed multipliers. Their values are irrelevant to this space.

Let $m$ bound the sum of the ranks, in the two CRT fields, of the matrix formed by restricting $M$ and the five early rows to $J_a$. One root-only bound is
$$
  m=2\left(|A\cap J_a|+\#\{0\le j<5:P_j\cap J_a\ne\varnothing\}\right).
$$
One can replace the first term including its factor two by the actual sum of the restricted root ranks. The projected whole-product part has dimension at most $1024m$. It is stable under simultaneous shifts by 64 since whole big addresses are kept. Thus the paired subspace used in the [one-factor calculation](../fifteen/argument.md#why-a-bad-pullback-forces-a-short-list) costs at most $512m$.

The additional ordinary products cost $c=4599$ for the eight B0 products and D0. Add 2,047 if $A$ meets $J_a$ and the root entries are not all constant polynomials. When $A$ misses the strip the root response relation vanishes there. Its functionals in general are fixed by the root and masks. Only the projected B0 multipliers need earlier values, and $T_0[I_a]$ supplies them all. If $J_a$ meets the first 32 big entries, charge the entire $2^{8192}$-pattern union and add 255 functionals per pattern. This can occur only for $a=r=0$. The union avoids conditioning on a realized binary product.

Consequently the whole list of possible bad raw readouts is fixed given $T_0[I_a]$. The projected equalities are necessary for a bad pullback on the fully observed fiber. Bounding these necessary conditions before revealing the rest keeps the raw atom bound valid even if $T_0$ alone determines $SU$. For $n=|J_a|$ the [packed list argument](../fifteen/argument.md#why-a-bad-pullback-forces-a-short-list) gives
$$
 2^b q^{-256n}\left(q^{128}16^{1024m+c+d}+2q^{64}256^{512m+c+d}\right)
$$
with $(b,d)=(8192,255)$ if the strip meets the first 32 entries, and $(0,0)$ otherwise. The following sufficient choices keep the total of the ten bounds below $2^{-78}$ by [integer comparison](transfer.py).

| Ordinary cost | First 32 touched | Groups | Largest allowed $m$ |
|---|---|---|---|
| 4,599 | No | $5\le n\le8$ | $2(n-5)$ |
| 4,599 | Yes | 8 | 4 |
| 6,646 | No | 8 | 2 |
| 6,646 | Yes | 8 | 0 |

In particular a strip meeting two residues can sometimes discard the shorter portion to restrict $I_a$ to eight rows. The rank test and group count must use the same addresses. This freedom does not require changing the encoded data.

## Returning to the selected draws

On the fully observed fibers with a surjective map, the ten outputs are jointly uniform. Apply the [same block moment and first-passing comparison](../fifteen/argument.md#cost-at-the-original-parameters). Let $N$ be the number of span tests, $b_*$ the per-test exponent, and $\eta$ the cost of discarded high digits for the fixed column. The additional preselection cost is at most $N2^{-b_*}+\eta$ beyond the $2^{-78}$ projection allowance. The [transfer check](transfer.log) bounds
$$
 \Pr[J\land E_{136}>5958000]\le
 2^{-90}+1.009(2^{-95}+2^{-78}+N2^{-b_*}+\eta).
$$
Here $J$ means reaching L3. The same right side bounds the joint tail at 427,000 for block 15 alone. The [partition allowances](../fifteen/argument.md#result) remain 64 and 114 parts per million in the stated cases, with no extra root-test failure term for a root certified in advance. This does not estimate the remaining score event, the other block losses or the distribution of later accepted witnesses.
