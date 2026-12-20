# Counting the common row

Use the two counts and three tests in [the statement](README.md). Set $N=512\cdot2048=2^{20}$. The following comparison grid bounds the mass of prescribing p complete lower digit polynomials and t complete top digit polynomials by
$$
                 2(127^p15^t)^{-2048}.                       \tag{1}
$$
We can hold unrelated original polynomials fixed. When some of the specified responses use planes from one polynomial, prescribe the selected lower planes first, then use the uniform top bound conditional on **all** lower planes. This does not give a bound on lower planes after fixing the top.

For the positive count, enlarge the centered values to $[-2^{31},2^{31})$. Density is at most $(2^{32}/q)^N<2$. The four low digits are independent, uniform on 128 values. The top digit is uniform on a translated interval of length 16 given them. The last polynomial vanishes with probability at most $2^{-31\cdot2048}$ directly in the original count.

For the signed count the exact lower digit set is $[-63,63]$. A lower digit of $-64$ cannot have its positive counterpart, and in its absence digitwise negation recomposes the negative without a carry. Let $r=\sum_{d=0}^3 128^d v_d$. The 15 top values $-7,\ldots,7$ always fit the centered interval. The additional value 8 fits when $r\le-50$ and $-8$ when $r\ge50$, since $q$ has half-width $2^{31}-50$. No other value fits. Exactly 99 lower choices satisfy $|r|\le49$. They have the three higher lower digits zero, since the least absolute contribution of any nonzero multiple of 128 with $|v_0|\le63$ is 65. Recomposition is injective. Thus there are $16\cdot127^4-99$ signed choices per word and at least $2^{31}$. Compare with a uniform lower tuple followed by a uniform legal top. The maximum density over N words is at most
$$
          (1-99/(16\cdot127^4))^{-N}<2 .
$$
This proves (1) and the same bound for the vanishing last polynomial. No restriction is put on how often an application uses such a row.

## One mask sum

The 64 coefficients of m have magnitude at most 2,048. Thus there are at most $B=4097^{64}-1$ nonzero possibilities. If a large factor of $X^{2048}+1$ kills m, its paired coefficients obey $a+\iota b=0$, $\iota^2=-1$. Since $2\cdot2048^2<q$, divisibility of $a^2+b^2$ forces both coefficients zero. Hence each nonzero m is a unit. On an L0 pass, all six short slots at root column c recover the response $mV_c$ by radix-eight recomposition. They therefore determine $V_c$ exactly. See [the early slot test](../fullrankearly/README.md#early-test) for the same short-slot projection and raw lift. The [earlier magnitude bound](../earlywide/README.md#digits-of-one-proposed-response) keeps the integer sum below $q/2$.

## The first two E1 witnesses

On each row interval of test 3 retain every lower position c with all six slots in the same S1 row r. Group them by starting column $j=6c-256r$ and remove one reference per group. The numbers remaining are 949 and 815. If the difference span fails there is a nonzero normal in $F^{128}$ annihilating all the differences at all Boolean choices. For each c and each of 16 lanes, combine its six scalar equalities against the reference using the weights $8^u$ for slots $u=0,\ldots,5$. The same normal then annihilates the lane of the difference of the two responses.

With the reference digits fixed, these 16 constraints on the response at c are independent, since each applies a nonzero linear form on a disjoint lane. Multiplication by m preserves the rank. Different nonreference lower polynomials are independent on the comparison grid, including those of the same original polynomial. Choose scalar pivots for this system before imposing the pass. Each pivot costs at most $1/127$. The union over both intervals, all nonzero m and all normals is at most
$$
             2 B q^{128}\left(127^{-16\cdot949}+127^{-16\cdot815}\right).
$$
The law of these 60 response rows uses the signs only through m and has no query dependence.

## Including all the earlier products

Outside the tail failure the law of x is uniform for every fixed common row, independently of m. In counting, use an independent uniform x and intersect with tail success after making the comparisons. Fix x, m, the 256 signs and an arbitrary value of the raw E0 partial of V. This last parameter has at most $q^{256}$ choices, since it contains 64 words of the degree-four extension. The corresponding partial at each signed row is the signed multiple by linearity of the [contraction](../earlywide/all.md#the-five-e0-rows). Counting all possible values avoids conditioning V on a partial. The signs, this value and x determine rows 60 through 108 of S1. Their span has dimension at most $5+1+11=17$ by periodicity on rows 66 through 108.

In response row r use all c satisfying
$$
        256r\le30\lfloor c/5\rfloor,\qquad
        6c+6\le256(r+1).
$$
Let $p_r,t_r$ be their counts by plane. Hold all other original polynomials fixed, leaving free the original polynomials of these selected columns. Earlier response rows are now fixed wherever the pass is possible. In one factor the span of the preceding response rows and rows 60 through 108 has dimension at most $r+17$. Choose coordinate pivots for that fixed span. Every pivot has at most $8^{2048}$ projected values since it is a radix-eight slot. If the row belongs to the span, these values determine the whole projected row. Each projected short slot determines its original coefficients by the [short-pair test](../retained/argument.md#scope). Thus they prescribe all selected $V_c$ on a pass. Use (1) on the prescribed values without restricting the grid by this pass.

Consequently for the joint count of V and x, a rank failure on a pass for any of the signs, mask sums or queries costs at most
$$
      4\cdot 2^{256}B q^{256}\sum_{r=0}^{59}
         \left(\frac{8^{r+17}}{127^{p_r}15^{t_r}}\right)^{2048}
      <2^{-45857}.
$$
The 4 accounts for two factors and the density. A union over attainable mask tuples instead of their sums would lose this estimate. A single x works across the counting tests because the same V has the same marginal image law in every orientation. A bad set of x of probability over $2^{-100}$ therefore costs at most $2^{100}$ times this joint fraction by Markov. The [arithmetic](tables.py) adds the exact upper bounds for the last polynomial, E1 witnesses and this enlarged rank exception, rounding each row estimate upward before summation. The sum is strictly below $2^{-45757}$. For every remaining fixed V use the ordinary prospective probability on x. Selection of the first passing tuple is paid only in [the final exception bound](images.md).
