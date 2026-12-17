# Two rows of response digits with shared setup

Private research, 16 December 2026. [Proof of the partial bound](partials.md) · [combination and correction](energy.md) · [verification](review.md).

## Result

Keep the direct one-group, one-chunk 30-variable fp32 dense profile, including its [73,231-byte length](../refs.md). Use a fixed root from the [56-entry family](../placement/argument.md#honest-inputs) passing either [placement test](../seven/setup.md), opening at zero, in the [ideal experiment](../carry/argument.md). This includes examples of rank one. This is a special choice of sparse witness. The root is fixed before drawing a single shared setup. Fresh ideal labels are independent and repeated setup addresses agree. The proof keeps the early first-success rule and uses the original cap of 4,096 L3 candidates. It gives no distributional assertion for one deployed seed.

Let $U$ count the weighted low plane of the entire selected L3 response. For S3 row $i$, let $T_i$ and $P_i$ count the weighted digit energies of its eight A3 images and its partial at the common endpoint. All are contributions to the L4 input. Put
$$
 X=U+\sum_{i\in\{0,5,6,7,8,9,10,11\}}(T_i+P_i).
$$

| Joint event | Upper bound |
|---|---:|
| L3 selects and $X>19,830,000$ | $2^{-174}$ |
| L3 selects, the [histogram condition](../joint/admission.md) holds, and $X>19,780,000$ | $2^{-174}$ |

The [calculation](bounds.json) gives 40,021 and 31,536 millionths of $2^{-170}$ respectively. These are joint masses before normalization. The proof controls 64 images and eight partials. It leaves rows 1 through 4, further energy and admission conditions, later folds and arbitrary honest witnesses open. No new proof data or random draws enter the construction. The comparison laws are analytical devices.

## What the two rows read

Write $R_n=\mathbb F_q[X]/(X^n+1)$ and $q=2^{32}-99$. One big setup slot contains 16 small slots of 128 scalars. From the [Z and T address maps](../independent/sources/akita-params/src/witness.rs#L337), response position $j$ supplies columns $3j,3j+1,3j+2$ in the concatenated S3 rows. Columns in rows 0 and 5 therefore read only
$$
 J=[0,170]\cup[853,1023].
$$
The last S2 block stores quotient and compression data in columns 192 through 839 by the [tail layout](../placement/rank.md). Thus no column in $J$ needs them. A clipped triple at either boundary is harmless.

Use the uniform tape before any likelihood comparison. Fix earlier one-draw coins. Start the [smaller observation tree](../images/rank.md) with big slots 0 through 3, $I=\{43r\}$ and $P=\{2r\}$ for $4\le r\le59$. Observe the formal B0 products and the first formal F0 product. This fixes S1, hence Z1 and E1. The T1 products of early rows are known from $P$. For a later row $r$ its T1 digits lie in columns $(15808+128r+i)\bmod1024$ for $0\le i<128$. Of the 28 possible later rows only
$$
 77,\ 83,\ 84,\ 85,\ 91,\ 92,\ 99,\ 100,\ 101,\ 107,\ 108,\ 109
$$
can meet $J$. Observe their T1 products. This fixes both new inputs and their partials at fixed fresh endpoint. Stop here. Every observation is affine after earlier answers, so a leaf carries the uniform law on its affine fiber. The [enumeration](rank.json) uses the schedule checked by [layout.py](../placement/layout.py).

## Where the probability of rank failure is evaluated

Return to the original uniform tape marginal to measure exceptions. Vary the raw words at $2r$ for $36\le r\le44$, fixing the rest. S1 remains unchanged since $I$ is disjoint, B0 uses slots at least 264, and F0 reads the first 32 big slots. Later T1 rows read columns at least 120. The nine early T1 polynomials are independent uniform $R_{2048}$ elements, each the product of a distinct uniform slot with the single unit in that S1 row. One may equivalently vary their raw field coefficients.

The 1,024 small columns of S2 block 20 occupy the 64 consecutive native groups starting at digit offset $20480-15808=4672$ small slots within T1. Each native group encodes 256 raw scalars as eight planes of two small slots. Keep the other raw coefficients fixed. The balanced digit injection gives a product reference of 1,024 independent vectors $x_j$ of 128 uniform logical digits in $[-8,7]$, at total density cost
$$
 D=(2^{32}/q)^{64\cdot256}<1.001.
$$
It suffices to pay this once in a comparison. The S2 tail may change freely since it misses $J$. Every other response contribution on $J$ is fixed. Thus for $j\in J$ before decomposition,
$$
 z_j=C_{20}\psi(x_j)+a_j ,
$$
with the same fixed signed weight-31 negacyclic challenge, and arbitrary fixed translations. Absolute coefficients are at most $30\cdot31\cdot16<q/2$. Extend the three balanced digits by reduction modulo 4096 on overflow, retaining every originally successful history.

Modulo two, $X^{128}+1=(X+1)^{128}$ and $C_{20}(1)=1$. Its inverse lifts modulo 16 by [liftInverse](../seven/Response.lean). The [packing map](../independent/sources/akita-types/src/field_reduction.rs#L185) has 32 singleton entries and 48 pairs equivalent up to permutations and signs to $(a+b,a-b)$. Each pair has image size 128 modulo 16 and contains all pairs of even residues. The low digit vector is therefore uniform on a coset of size $16^{32}128^{48}=2^{464}$ containing a translate of all even vectors. In particular every even coordinate shift preserves the coset. Neither the middle nor the high digit needs any independence from the low digit. The independent objects in this argument are the complete triples at distinct $j$ in the reference law.

## Rank of the sixteen images

On the short observation leaves the two rows are fixed. Consider the linear map on leaf directions to all sixteen A3 products. If it fails to be onto, a nonzero linear functional on the products has its pullback in the row space of the observations. Use the perfect pairing given by the constant coefficient of a product. It is nonsingular since the monomial basis pairs with its signed inverse powers. Pick any A3 output row $a$ where the two functional coefficients in $R_{128}$ are not both zero. Restrict the identity to whole big slots
$$
 J_a=[32a,32a+31]\setminus(I\cup P\cup[0,3]\cup[120,127]).
$$
Every other A3 output row disappears. There are fewer than $q^{256}$ choices for this pair of coefficients, regardless of the other outputs. B0 uses none of these slots. Only $a=0$ may require a formal F0 dual, with at most $q^{256}$ choices. Its coefficients are fixed during the source variation above. Early T1 rows have no support here.

For $a\le3$ no later T1 row contributes. Otherwise the remaining observation pullbacks lie in a span of at most twelve vectors over $R_{2048}$, by ring linearity of those T1 products. The two CRT fields have degree 1024, since $q$ has order 1024 modulo 4096. In each component choose at most twelve pivot slots so coordinate restriction is injective on this span. Their union has size at most 24 and depends only on S1. The coordinate transformation between one big dual and its sixteen small duals is invertible and local to that slot.

| A3 output $a$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Slots in $J_a$ | 16 | 16 | 16 | 12 | 32 | 31 | 31 | 32 |
| Minimum outside the pivots | 16 | 16 | 16 | 12 | 8 | 7 | 7 | 8 |

With the functional fixed, choose one new row with a nonzero coefficient. Each nonpivot slot contains at least four complete triples in that row. Choose four, and fix all sources except those triples. The pivot entries now determine the entire putative span element. At each chosen low digit, the other row is fixed. Its positions are disjoint. A nonzero dual coefficient is nonzero in at least one CRT field of $R_{128}$, so the projected packed low digit is prescribed there. Projection is injective on these packed low digits. A difference has physical coefficients of magnitude at most 30, and vanishing projection implies $u^2+v^2=0\bmod q$ for each coefficient pair, forcing zero since $2\cdot30^2<q$. Packing is invertible over the odd field.

Each site therefore costs at most $2^{-464}$ in the reference law. If $n_a$ is the second line of the table, a union bound for rank failure is
$$
 D\sum_{a=0}^7 2^{8192(1+[a=0])-4\cdot464 n_a}<2^{-4796}.
$$
This is a bound across leaves. On each good leaf the map is onto, hence all sixteen outputs are jointly uniform conditional on its answers. Testing rank requires no actual output value. This calculation cannot be used while holding all of S2, the full A3 matrix or the entire transcript fixed. The [integration order](energy.md) explains exactly when the shorter tree applies.
