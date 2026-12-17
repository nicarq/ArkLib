# Conditional rank on the shared setup

[Outcome](argument.md) · [Earlier rank proof](../selectors/rank.md) · [Construction](history.hpp) · [Test](check.cpp) · [Local systems](system.hpp)

## Observation order

Use the [root family and shared tape](activation.md), now with **arbitrary fixed** allowed labels, signed digit positions and signs. Use the [same ideal early coins and the tensor calculation](../selectors/openings.md). The following is a sufficient condition on early observations. It averages over still unobserved tape values, with no claim about an already specified full setup. Assume the scheduled first proposals at L0–L2 were encodable and the tensor factor is nonzero. A certificate may fail at any subsequent test.

1. Reveal the tape from big slot 640 onward, the first four big slots, all A0 positions $k$, all D0 reads, and B0 reads at big slots at or above 320. Calculate $T_0$ including signed combinations, $E_0$ and the ordinary D0 product. The consistency quotient vanishes because these partials use carrier zero only. The root product discrepancy likewise vanishes for constant signed unit input digits.
2. Observe the eight **ordinary** B0 products with the now fixed $T_0$ digits. This preserves the high halves while leaving the low B0 tape entries eligible for perturbations. With those observed, fix the first ordinary F0 product. The remaining F0 and H0 maps read the fixed prefix. This determines $S_1$.
3. Observe $T_1$, the ordinary A1 product against $Z_1$, the four ordinary B1 products, the ordinary D1 product and the first ordinary F1 product. The earlier chain calculation fixes the other F1 and H1 outputs. Compute the partials and consistency terms as in [the opening proof](../selectors/openings.md). This fixes $S_2$, $Z_2$ and $E_2$. Observe the two D2 values, their derived H2 data and the lower five A2 rows. Only the interval below 320 can still vary in these observations.
4. At each step, once the earlier values have been observed, the remaining observations just specified are affine in the tape entries then available. The conditional low tape is uniform on its affine solution set. The interval $[320,640)$ outside the already revealed addresses remains independent. No high image, B2 pair, or selected L3 proposal has been used to choose the observations.
5. For each high A2 output row $a=5,\ldots,9$ separately, use all small columns $j$ for which $64a+\lfloor j/16\rfloor$ is free. In both CRT components of $R=R_{128}$ test each incoming row of $S_2$ against the span of all the others on these columns. Keep an image only when deleting its row lowers rank in **both** components. Observe all other high images. Those kept are independent uniform elements of $R$, even after that observation. Any nonzero linear combination of retained rows in the discarded span would put a retained row in the span of all the others, contradicting the test. Different high rows have disjoint free addresses. This [test](history.hpp) handles partially dependent inputs without declaring an entire setup row unusable.

The low system uses only the values fixed here, indices of kept images and the known constraints. Passing it does not condition on retained digits. This order is important for the probability calculation.

## Low directions and the ordinary products

An A3 output group $g$ acts on small setup columns $512g+j$, $0\le j<512$. There are eight groups. Permit only big slots below 256 outside A0, D0 and the four-slot prefix. The solver first excludes B0 reads, then can release them by enforcing the affected ordinary products. It normally avoids all $S_1$ reads apart from row 109 in groups 4 and 5. As a fallback allow row 109 in another group or one additional row $r$. On such a group impose the local reduced $T_1[r]$ variation equal to zero in all 2,048 coordinates when $r\ne109$.

There remains at most the variation of $T_1[109]$ globally. Reducing the preserved ordinary A1 response product gives
$$
 0=\langle\Delta A_1,Z_1\rangle=\sum_r c_1[r]\Delta T_1[r]=c_1[109]\Delta T_1[109].
$$
The carrier challenge is a unit, checked in both components and embedded by $X\mapsto X^{16}$. Thus $T_1$ is fixed. The full ordinary response product also fixes the quotient. In particular, a group can use columns occupied by row 109 even when that row's product constraints have already been handled in another group.

On the allowed columns the earlier ring constraints are restrictions of A2 and D2. Add the fixed A3 rows and any fixed, previously unhandled B2 row touching this group. Each added row must increase rank in both CRT components. The first six A3 rows are fixed $Z_2$ rows. Rows whose entries include high digits or F2 bits are treated separately. The [logical digit addresses](system.hpp) for A3 row $b$ are $512b+j-3312$ and for the two B2 rows $512g+j-2400u$ with $u=0,1$. An address is an image digit only in $[0,2400)$. The same digit can occur in both representations.

The scalar conditions have the following indices.

| Index | Constraint | Maximum dimension |
|---|---|---:|
| 0, 1 | First F0 and F1 ordinary products | 255 each |
| 2–5, 6 | B1 slices and D1 ordinary product | 511 each |
| 7 | A1 ordinary product with $Z_1$ | 4,095 |
| 8–15 | B0 ordinary products | 511 each |
| 16 | Additional local reduced $T_1$ equation | 2,048 |

Use only as-yet unhandled coordinates that the current group can affect. For each column the interval from its first nonzero multiplier coefficient through its last nonzero coefficient plus 127 contains the full ordinary-product support. Take the union of these intervals over the group, subtract handled coordinates, and require full scalar rank on what remains. This is a conservative support bound. In [fresh0](revised/fresh0.log), D1 coordinates 0–509 are handled in group 2 and coordinate 510 in group 5. The original test mistakenly demanded all 511 immediately. Each local constraint 16 is imposed independently.

To certify projection onto free columns, reserve the union of the pivot columns in both components. For each nonpivot column lift its unit position into the common kernel of the ring constraints and fixed outputs by CRT. Evaluate all 128 shifts on the scalar conditions. Reserve an extra column whenever this increases the scalar span. Full scalar rank on this reserve lets any prescribed values on unreserved columns be lifted and corrected using only the reserve. The [shift calculation](correct.hpp) works with ordinary products, followed by negacyclic reduction only for constraint 16. See the [earlier proof](../denseb/rank.md) and [direct product tests](correction_test.cpp).

## Moving rows and the actual B2 pair

Test a proposed pair $y\in R^2$. A3 row 11 has first F2 bits in $[80,144)$ and second F2 bits in $[208,240)$. Both are deterministic given $y$ and the fixed prefix. The solver can ignore their entropy, exclude all these positions and the row's fresh digits to make it fixed, or exclude the second interval and use the first interval as binary randomness. The last option requires a joint comparison with a uniform pair.

Over independent full 32-bit codewords, a raw or packed fresh nibble plane has 512 bits. A first F2 plane contains 128 distinct bits of the negated pair. The radix-16 representation uses a bijective 32-bit code on the full grid and the actual $q$ words select a subset. The sign convention on $y$ is a permutation. For the joint rank estimate the total density cost is
$$
 \delta_* \le (2^{32}/q)^{19200+256}\le q/(q-99(19200+256))<1.001 .
$$
The first F2 bits are independent of image digits here. No selected binary bit is used through a second F2 map in its group. Every nonzero difference in each alphabet is a unit, by the two CRT projections and the bound 30 on the packed coefficient differences. This applies to first F2 planes too.

For each nonempty subset of $k$ moving rows, select at most one random entry in each unreserved column. Require its source digit plane to occur exactly once across all columns of the subset, **including the reserve**. Let $a$ count selected 512-bit columns and $b$ the additional binary columns. The solver checks $4a+b\ge32k+4$. There are at most $q^{128k}$ nonzero tuples of base-field dual functionals with this support. For one tuple fix all other entries. Two admissible values for one selected entry would give $\lambda(dx)=0$ for every $x\in R$ by testing a lifted single column, with $d$ the nonzero unit difference and $\lambda$ nonzero. This is impossible. Thus at most one assignment to all selected entries works, costing at most $2^{-512a-128b}$. This is the surjective case of the projection idea in the [consultation](consult.json).

To see why local tests suffice, take a global dual output relation modulo all observation constraints. Restrict it successively to the recorded groups. Earlier handled scalar multipliers and B2 functionals have already vanished. Unhandled constraints outside the current support restrict to zero. On the kernel of the local fixed rows and scalar maps, the moving-row estimate eliminates every remaining moving output in this group. The independent fixed outputs and the surjective scalar correction then eliminate their multipliers as well. Any scalar coordinates never encountered are identically zero on the selected directions. Require all eight groups and both B2 outputs handled. Taking a union over up to 255 nonempty subsets in each group costs at most $8\cdot255\delta_*2^{-512}<2^{-501}$. Dependencies between groups do not require multiplying probabilities.

Finally apply the [actual-pair argument](../denseb/rank.md#using-the-actual-b2-value). When B2 lacks rank the joint test fails for every pair. Otherwise the actual B2 pair is uniform on the low affine set, so its failure mass equals the one from an independent uniform pair. On a passing pair all 96 A3 images are uniform jointly conditional on the high inputs and pair. Integrate these images before dropping the rank indicator in nonnegative moment bounds. No independence of rank and raw energy is assumed.
