# Sparse frequencies on a single native product at a time

Use the labels of [the upper two bits](projection.md#a-test-with-restricted-frequencies). Fix one such label. On a fixed tape, independence of masks across h rows gives the product of h squared moduli for its squared bias. Hölder over U bounds the average by the geometric mean of the h individual $2h$ moments. Each uses just one uniform native image and the original mask law. Enlarge its 2,048 words to the centered 32-bit grid at cost $(2^{32}/q)^{2048}<2$ on the nonnegative moment. The same estimates apply in every row. This costs the factor two once, regardless of how many rows coincide.

## Lane orders

There are $16L$ lanes indexed by position and offset modulo 16. Each has 128 taps from the label. The active taps lie outside the multiples of four. A nonzero lane has order K equal to 8 or 16. Divide its taps by $16/K$ to get a primitive polynomial modulo K. Write v for its order at $1+X$ after binary reduction, $0\le v<128$.

Each lane contributes to the 128 phase arguments of the mask coordinates by negacyclic multiplication, up to reversal and shift. Coordinate 127 is never used. By the [ring calculation](../dependent/powers.md), the map onto the first 127 entries has index $d_v=2^{(v-1)_+}$ in the order-K grid and the transpose kernel has that size. The same argument covers these longer tap vectors. In $(\mathbb Z/K)[X]/(X^{128}+1)$, $2$ is a unit times $(1+X)^{128}$ and the primitive polynomial is a unit times $(1+X)^v$. Its image contains all doubles and has index $2^v$. Adjoining the missing coordinate halves the index when $v>0$. The kernel on all 128 entries is contained in $(K/2)R$ since $v<128$.

Write $\psi(z)$ for the characteristic function of the actual mask on the vector of 127 phase arguments in $(\mathbb Z/16)^{127}$. For uniform independent arguments on any cosets of the subgroup of order K, [uniform](../dependent/powers.py) gives the [upper bound](../dependent/powers.md#two-products-for-the-actual-mask) $U_K$ for $\mathbb E|\psi|^{2h}$. It is also valid taking all 128 entries uniform since $\psi$ ignores the last one.

## Two pointwise bounds

Keep all active lanes in the phase. In any selected lane at most sixteen digit sites are tops, the other sites are lower digits. Top choices are uniform on four consecutive values, with the shift determined by lower digits of that word. Lower digits are independent uniform on eight grid points.

First use one distinguished lane of order K, with all other inputs contributing offsets. For any top outside the lane whose phase is used and whose shift can depend on this lane, enlarge its four choices to all five values in $[-2,2]$ with factor $5/4$ on the nonnegative moment. This can affect at most 128 words and at most sixteen sites per other active lane. After this enlargement freeze the other lower digits and the top choices used outside the distinguished lane. Top digits in the lane still have four choices given lower digits. Unused tops need never be exposed. When using the last active position, no enlargement is required. The top of a word follows its lower layers in stream order, and distinct lane offsets in the same position use disjoint words.

* For order 8 the relative density before multiplication on the 128 entries modulo 8 is at most $2^{16}$. Applying the projected map costs an additional $d_v$. Thus with n active lanes the moment is at most $U_8\, 2^{16}d_v(5/4)^{16\min(8,n-1)}$.
* For order 16 use all 128 output entries. Multiplication is injective on the allowed inputs, because any two inputs in a fiber differ coordinatewise by multiples of eight, while lower coordinates have range seven and top coordinates range at most four. Thus the density is at most $16^{128}/(8^{112}4^{16})=2^{144}$. We use $U_{16}2^{144}$ when there is no order-8 lane by selecting a lane in the last active position. With both types we allow an additional factor $2^{42}>(5/4)^{128}$.

For the second bound take all t lanes of one fixed order K. The function $|\psi|^{2h}$ has nonnegative Fourier coefficients. They are probabilities for the difference of two independent sums of h masks. For each residue class of its frequency vector modulo K the sum of these coefficients is at most $U_K$. In fact orthogonality writes that sum as the average of $|\psi|^{2h}$ times a unit-modulus character on the subgroup of order K in each entry.

At any frequency the [single-word inequality](../eightrows/detector.md) bounds the absolute grid expectation of the phase by the product of the tabulated weights W on lower digits and V on tops. This includes words shared by different lanes. Drop all factors from other orders, since the weights are at most one. The remaining factors depend only on the residue modulo K. Sum their product over residues by Hölder with exponent t across these lanes. Each full output of a transposed lane map occurs at most $d_v$ times. For
$$
 a=\sum_{r=0}^{K-1}W_{16r/K}^{\,t},\qquad
 b=\sum_{r=0}^{K-1}V_{16r/K}^{\,t},
$$
the resulting upper bound is
$$
 U_K\left(\prod_{i=1}^t d_{v_i}\right)^{1/t}a^{112}\max(a,b)^{16}.
$$
The geometric mean of indices is essential here. The single-lane bound for order 8 can separately use the minimum index.

## Summation

[sparse_orders.py](sparse_orders.py) sums the bounds above. For one primitive lane of order K and binary valuation at least v the number of strings with j active taps is
$$
 \sum_{i=1}^j C_{128,v}(i)(K/2)^i {128-i\choose j-i}(K/2-4)^{j-i}.
$$
Here C counts binary words of weight i in the ideal of order v by the [binary code recursion](../eightrows/rowbounds.py). Each odd tap has $K/2$ lifts. Each even active tap has $K/2-4$ lifts since a multiple of four in the original label is forbidden. Use these counts at degree $j-1$, recording taps in excess of the first per lane. Multiplication gives the counts for t such lanes. For the geometric mean, difference successive v counts in each lane and multiply its exact-valuation coefficient by $d_v^{1/t}$ rounded upward to units of $2^{-24}$, before taking the t-th power. Every root is verified by integer powers.

For t lanes of order 16 and u of order 8 use $\binom{16L}t\binom{16L-t}u$ assignments. Sum the convolution through degree $4j-t-u$ for moment parameter j. Take the least of the resulting bounds including the trivial one. An additional estimate splits the order-8 lanes by their minimum valuation in bins $[v,v+4)$, using the difference of the unweighted powers. In each bin take the cheaper of the order-8 single-lane price with $d\le2^{v+2}$ and the order-16 estimates when available. The general order-8 single-lane price with factor $2^{58}$ also permits the geometric mean because the minimum is smaller. The script checks the unweighted count against $\sum_{r=1}^{4j}\binom{2048L}r12^r$. The [result](sparse_orders.log) bounds the sum before the single factor two by the $S_L$ of the projection table.
