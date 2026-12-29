# Arbitrary conditional rank defects

This replaces the two disjoint eligible bases of [wordbases](wordbases.md) by a sufficient price involving the number m of missing ranks, for **every** support of the relations. There is also a sharper option using projected collisions on arbitrary subsets. Keep the common indicator, d and geometry of halfbands or quarterbands.

Hold Y, the other C readings and any omitted T words. Of the remaining T words take free coordinate pivots x for their variations at fixed Y. Write the other m words as

    p = Lx + Ay.

Conditional on Y=y, x has independent uniform coordinates. Use independent complementary setup coordinates V as in wordbases. Write c for the sum of ℓ−1 on omitted words, dependent words p, and two optional disjoint lists G₁,G₂ among the free words. In particular both lists may be empty. They need no rank condition. Use

    K = 44(4096−d) − 21504 − c,
    h = (3.11K − .13 min(K,46080))/44

for K≥0 as in wordbases. The fourth power of any tested coefficient is at most

    2^(−h) B³ Pr[Le=0] sqrt(C₁ C₂).

Here B is any common upper bound on the number of possible Lx given the free words' outside digits J. One may use q^rank(L), or the product over independent constraint rows of their individual support sizes, capped also by the size of the box of x. In the support calculation one may translate each box arbitrarily. All probabilities on the right use the **independent reference process on the free words** of wordbases. Thus e is the first increment and f the change in base in the second square. Cᵢ is the collision probability of the joint pair (L_{Gᵢ}e_{Gᵢ}, L_{Gᵢ}f_{Gᵢ}), using the indicated column restriction of L. Empty lists give one.

In particular taking no lists and bounding all probabilities by one costs less than 96m fourth-power bits at positive m, in addition to c≤10m if there are no other omissions. It is enough that the remaining exponent reaches the target. Unlike dropping a whole relation support, this charge applies unchanged to dense defects. The collision refinement does not presume the increments are uniform.

## Unnormalized squares

Condition on Y,V,J and split the inner mean into unnormalized pieces indexed by z=Lx. Cauchy–Schwarz costs B for the squared sum. For each piece bound the squared mean by the product kernel of wordbases applied to the original phase and indicator times 1[Lx=z]. This uses positive semidefinite domination on the whole free box. Thus the outside measure for the paired integral is the independent kernel law. Equality of labels inserts 1[Le=0]. Now the dependent words stay fixed during a pair. The A multiplier is unchanged, and its residual phase depends only on Y,J,z and the free increments e. Indeed e gives the setup increment through the fixed linear coordinates, with Y,V unchanged. This reasoning includes dependent words sharing arbitrary digits with A.

Use a second Cauchy–Schwarz on Y,J, kernel component flags, e and the counting index z, leaving V and the free base in the inner mean. Restrict this outer integral to Le=0 and to the at most B labels possible given J. Its mass is at most B Pr[Le=0]. Together with squaring the first cost this gives B³ Pr[Le=0]. The inner square redraws the free base independently given J, flags and e, and V independently. Its two label indicators sum over z to 1[Lf=0]. Both labels have been used **without normalizing any conditional law on a label**. This avoids inverse fiber probabilities. Before the second square the A phase and A indicator may be removed inside each absolute value.

Simultaneous translation by ker T preserves this restricted law as in wordbases. The translation fixes x and p and changes Y only through shifts annihilated by A in the displayed linear representation. Thus it also fixes all the restrictions on the free variables. Averaging over the translation imposes the projection implication at the four passing B corners, then one may drop their indicators. The dependent words are fixed across the four corners. We obtain the independent free reference probability of the projected raw event with the two constraints Le=Lf=0, times the cost already given.

## Projected collision refinement

Expand the projected event and the two constraints by character orthogonality. For any fixed character of the projection the latter two expansions use a uniform average over α,β in the dual of the label space. On words outside G₁,G₂ use the wordbases modulation inequality with zero base frequency. Each such factor is bounded by its own unmodulated, nonnegative characteristic. The remaining uniform average is at most the product of the two root-mean-square norms on the lists. For each list its factor is the Fourier transform of the pair distribution in Cᵢ with a unit phase inserted under the pushforward. Parseval bounds its normalized mean square by Cᵢ, since each weighted atom has modulus at most its unweighted mass. This works even for rank-deficient or interval-valued lists. Now average over the projected character and apply the m=44 raw-row Hölder estimate of wordbases to the unmodulated product excluding the two lists. This proves the stated bound.

For example if two such lists both consist of complete coordinates whose maps onto the label space have rank equal to the label dimension r, then C₁=C₂=q^(−2r) and Pr[Le=0]=q^(−r). These cancel B³ at B=q^r. They are needed here only for that exact cancellation. The independent reference law and the inequality remain valid with no lists.

## Uniform refinement to 80.3 bits per defect

Use the conditional deficit m of all T at fixed outside readings. Write h₀ for h above at c=0. Then the fourth-power exponent is at least

    h₀−80.3m.

In particular at d=1536 any 44 missing ranks still give 2756 bits, and at d=1968 any two still give 4776 bits. Run [coset.py](coset.py) beside [carryrange.py](carryrange.py) and [rankcarry.py](rankcarry.py). This result needs no two-basis test.

Hold all length-one words at zero cost. On the remaining annihilator matrix of rank m′≤m apply the argument of [matroid](matroid.md) with **three** independent sets and with every column eligible for this algebraic selection, regardless of A. The shortest-path proof is unchanged with three classes. Thus one may omit at most 3(m′−r) additional words, so that the remaining matrix has rank r and admits three disjoint bases. Equivalently choose S maximizing 3(m′−rank(outside S))−|S|, and omit S. Of the three bases choose one of smallest total weight ℓ−1 as dependent P. The other two are G₁,G₂. Solving the equations on P gives L whose two guard submatrices are invertible. Unlike the eligible-basis proof, P stays completely fixed in each pair.

For the guard words only, replace the wordbases kernel by an independent redraw conditional on J, which is itself the constant averaging operator. There is no use of a modulation estimate on these words. At any fixed J on a partial guard, write n for the interval length in its consecutive integer coordinates. The increment e has probabilities (n−|e|)/n². Conditional on e, f is the difference of two independent uniforms on the intersection interval of length t=n−|e|. All possible increments embed injectively in the field after any suffix rescaling. The collision probabilities of e and of (e,f) are respectively

    A(n)=(2n²+1)/(3n³),
    C(n)=Σ_{|e|<n} (2t+1/t)/(3n⁴) ≤ 2(n+1)/(3n³).

Indeed a uniform interval difference of length t has collision probability A(t), and Σ t=n². Mixing over J cannot increase these beyond their largest conditional bounds. Use the minimum n for each length over both orientations. For whole words the two collisions are 1/q and 1/q². Each guard submatrix is invertible so the collisions on its output are the products of those on its independent words. By Cauchy–Schwarz between the two guard contributions to Le, conditioning on all other increments, Pr[Le=0] is at most the geometric mean of their e collisions.

The product of these bounds in the fourth-power estimate therefore contributes at most the square root of the product of A and C over all 2r guard words. Also B≤q^r. The cost in c of the three bases is at most 3/2 times the total guard weight, by choice of P. Each unit of c loses at most 3.11/44 bits. For every possible length the checker verifies

    96+log₂(A C)+3·(ℓ−1)·3.11/44 ≤ 80.3

using the upper bounds and rational powers. Half the sum over guard words accounts for the whole cost of these three bases. Each additional omitted word costs at most ten units of c, so the others lose at most 30·3.11(m′−r)/44 bits. This proves the claimed uniform inequality in the positive-exponent range. Else use the trivial probability bound.
