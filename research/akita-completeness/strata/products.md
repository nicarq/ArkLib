# Joint T1 projections through the change of pattern

Use the [fixed input tests](README.md#sufficient-tests-for-a-fixed-table) and a prospective L0 proposal. All bounds in this note are before selection. Until the T1 projections themselves, use only the input, coins and prototype products X. In particular all products for distinct prototypes have the independent uniform law in this count. Intersections of good events are taken by a union bound on their complements.

## Pure rows and one cut

In row $r=66,\ldots,108$ the entry of $S_1$ at c is slot u of the image at root index i, with
$$
            256r+c-16768=11i+u,\qquad 0\le u<11.
$$
A slot consists of eight consecutive width-256 planes from the 88 planes of the image. The same rule applies to row 65 at $c\ge128$. Use the [actual placement](../moving/history.hpp#L122) with the [corrected early radix](../reference/model.py).

Form eleven templates by taking rows 66 through 76 with the prefix cycle continued indefinitely. They need only the prototype products on that cycle. Moving forward eleven rows adds 256 to i, so every pure row wholly in the prefix equals its template, with index $66+(r-66)\bmod11$. The signed case uses the same phase in every cycle.

If there is a fresh suffix, it begins at big slot $16768+11n$. The boundary lies at or after the beginning of row 71. If it lies strictly inside a pure row, call that row the transition. Its first fresh entry is slot zero of the first fresh label. Every later pure row is wholly in the suffix. The templates are retained as extra generators even if some do not appear as complete rows.

## Two minors

We need the following ranks.

* For all thirteen blocks, rows 60 through 65 and the eleven templates have rank 17 on $[0,235)$. For the split rule require only rank eleven of the templates there.
* The **actual** eleven pure rows 66 through 76 have rank eleven on $[224,235)$ in both cases. Some of these rows can differ from their templates.

For the first test on all thirteen blocks choose a square minor using the five E0 rows and the twelve vectors in [the cycle test](cycle.md). For the split version take the eleven template columns 224 through 234. The slot-zero entries there are a signed permutation matrix when all other slots are set to zero. This last fact holds for the actual eleven rows too, since the slot residue depends only on r and c.

Use the [piecewise polynomial test](../signed/tail.md#before-the-last-two-products) separately in each large field. Vary the first 256 native words of each distinct product involved. At most 128 products occur for the templates. For the actual minor only the labels at slot zero need vary, at most eleven. Hold all other words fixed. Partition each varying centered word into intervals where every digit above digit zero is fixed for each sign used. At most $2(\lceil q/8\rceil+2)$ intervals suffice. On a product of intervals the first group of 256 words enters via an injective field variable of degree below 256 in the ring indeterminate. Only slot zero varies, and its linear term is that variable with the appropriate sign.

In the top homogeneous part of the determinant substitute one for every such variable. The result is the chosen nonzero minor with the formal slot-zero vectors. In the 17-row case its degree is twelve, because the first five rows are constant. The smaller determinants have degree eleven. This tests a polynomial identity, so the substitution need not be attained by a word in the interval.

For a nonzero polynomial of total degree d on product sets, the zero fraction is at most d times the sum of the reciprocal set sizes. This follows by induction on variables and the univariate root bound. Summing over products of intervals cancels each reciprocal against its group size, leaving at most $(2(\lceil q/8\rceil+2))^{256}$ choices of intervals in that group. Both minors in both fields thus cost at most
$$
     2\cdot128(12+11)
       \left(\frac{2(\lceil q/8\rceil+2)}q\right)^{256}<2^{-499}.
$$

## The fresh suffix

First compare a transition, if present, with just the 17 rows above for the full calculation or the eleven templates for the split one. The test is **before** adding any early response rows.

* If there are fewer than 22 fresh slots, their start column is at least 235. The projection on $[0,235)$ is fixed by the cycle and determines all coefficients in a possible dependence by the first minor. In particular it specifies the projection of the first fresh slot. By shortness this gives the eight low planes of 256 uniform words of its image. Their prescribed probability in either field costs at most $2/8^{2048}$ by the centered 32-bit grid.
* Otherwise the first two fresh labels occur completely in the transition row. Hold the earlier generators fixed. Their span takes at most 17 pivots. Thus membership fixes both full products up to at most $8^{2048\cdot17}$ possible short-slot patterns. The loss on one field is at most $(8^{17}/q^2)^{2048}$.

Add the 60 early rows now, using the [early test](tables.md#the-early-tests). Their independence modulo W suffices because W includes all the generators used so far, including the transition. For the split rule the unused E0 rows and row 65 are still in W.

Finally test the entirely fresh pure rows in order against W, the 60 early rows and all preceding fresh rows. There are at most 38 such tests per field. For any chosen row, the preceding space has dimension at most $18+60+37=115$. At least 22 **complete** labels of that row belong to no preceding row or template. Their images are independent uniform before testing them. As in [the full-row count](../fullrankearly/README.md#adding-the-remaining-rows), membership requires that 115 pivot entries or fewer specify these 22 products. The conditional loss is at most $(8^{115}/q^{22})^{2048}$ in one field. This uses only the span fixed by the earlier products. It ignores passage of the other tests, including the second minor if it used some of these labels. Incomplete labels shared by successive rows do not enter the count.

With the two early exceptions, the [total selected cost](count.py) of these tests is below $2^{-94}$ using the factor $251/250$. On the resulting raw fibers the first 60 rows are independent modulo **all** of rows 60 through 108. The selected early rows, the eleven templates, the transition if present and the wholly fresh rows are jointly independent in each field. For the full rule also include rows 60 through 65. Under the split rule omit these six rows from this joint assertion.

## From rank to products

On fixing X and the coins, all these rows are fixed. The tape below 256 remains uniform by the tail test. Surjectivity in both fields gives uniform T1 products on the indicated sets, identifying periodic copies. In particular T1 products 0 through 26 are jointly uniform even after fixing T1 products 27 through 108. The same implication holds after fixing the ordinary B0 products by the [prefix repair](images.md#the-b0-products). No A0 or D0 observation is needed for that implication. Further restrictions enter by comparison of nonnegative integrals on the original experiment.
