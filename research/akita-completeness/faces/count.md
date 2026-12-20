# Counting a pair of opposite faces

Use the scalar digit phase $h_a$ and the ordinary cube moment from [the group test](../residualrank/cubes.md). Put $Q=2^{32}$, $q=Q-99$, $A=256$, $B=16^6$ and $D(x)$ equal to the eight ordinary hexadecimal digits of $99+x$ on $[0,q)$. Given $d$ independent uniform steps and an independent uniform basepoint in $\mathbb F_q$, let $B_d$ bound the probability of
$$
 \sum_{S\subseteq[d]}(-1)^{|S|}D(x_S)=0 .
$$
This also bounds the probability of any specified value of the sum. Its characteristic function at $a$ is a Gowers power and hence nonnegative, so Fourier inversion gives the largest mass at zero. We use $3\le d\le7$ and the sums of digits do not wrap in $\mathbb F_q$.

## Orient the shared steps before padding

Write a cube as two faces with independent uniform basepoints and $d-1$ common steps. Negating a common step amounts to translating both basepoints and exchanging the faces in that direction. It preserves the test. Hence we may take the representative of each common step in $[0,(q-1)/2]$, with each nonzero representative occurring twice. This orientation uses the actual field.

For an upper bound pad each of these $d-1$ inputs to uniform integers in $[0,Q/2)$ and the two basepoints to uniform integers in $[0,Q)$. A step has mass at most $2/q$ and a basepoint mass $1/q$, so the cost is $(Q/q)^{d+1}$. Use $x=Bv+t$ per input. On the padded law the high parts of the steps are independent uniform in $[0,128)$ and those of the basepoints in $[0,256)$. All low parts are independent uniform in $[0,B)$. Discard $t>B-100$ in any input at cost at most $99(d+1)/B$. Remaining inputs are in $[0,q)$.

A face vertex uses its basepoint and $j$ steps. If $w$ is the quotient of their sum by $q$, its canonical representative is
$$
 B R+\sum t+99(1+w),\qquad R=\sum v-Aw .
$$
Since $0\le w\le j$, the trailing term belongs to $[0,(j+1)B)$. The representative belongs to $[99,Q)$, so $-j\le R<A$. At this vertex allow every lift of $\sum v\bmod A$ into that interval. Each lift prescribes $w$. If all digit differences vanish, so does the alternating sum of the representatives as integers. The additive input terms cancel, so the alternating sum of the $w$ is zero. Therefore the alternating sums of the lifts must be equal on the two faces.

## Two histograms

For fixed high steps and one possible high basepoint, the vertex at subset $S$ of the $d-1$ indices has an unlifted residue $z_S$ and a second choice $z_S-A$ precisely when $z_S\ge A-|S|$. Let $m$ be the number of such vertices and $v_-$ the number of them with negative sign. Call the basepoint valid when $m\le7$. If a basepoint on either face is invalid, charge probability one for these high inputs. This also deals with steps equal to zero. No estimate discards these cubes for free.

At a valid basepoint let $a$ be the unlifted alternating sum divided by $A$. This is integral since the face dimension is at least two. For every $0\le j\le m$ enter $\binom mj$ into a histogram at $a+v_--j$. This counts the choices of lowering a positive vertex or leaving a negative one unlowered, relative to the largest possible sum. Accumulate across valid basepoints. The faces have the same histogram. Its sum of squared bin counts gives the number of lift assignments with both basepoints valid and equal alternating sums.

Average this count over all high steps in $[0,128)$ and divide by $256^2$ to get $C_d$. At the same normalization add $256^2-n^2$ per step tuple, with $n$ the number of valid basepoints, to obtain the separate rejected probability $R_d$. The high steps allow permutation symmetry. No sign symmetry of these truncated lifts is required.

For each surviving assignment, only the six low digits need testing. Their inputs have specified additive offsets at every vertex. Drop the restriction on $t$ and use [reflection of the mixed cube](../residualrank/cubes.md#one-digit-in-an-additive-cube) for two digits at a time. Indeed a pair is the base-16 decomposition of the sum modulo 256, with fixed offsets after exposing lower digits. Test the two integer equalities by averaging over two frequencies. At fixed frequencies the vertex functions are translates, so reflection bounds the result by the ordinary cube moment on the group of order 256. Averaging the frequencies gives the probability $P_d$ that **both** digit differences vanish on that ordinary cube. The next pair of input digits is still independent uniform. This costs at most $P_d^3$ per assignment.

Compute $P_d$ with the same opposite faces, taking steps uniform modulo 256. Record the alternating sum of residues divided by 256 and that of the low digits divided by 16. Equality of both recorded sums is equivalent to equality of both digit sums. Sum the squares in this joint histogram and divide by $256^{d+1}$ after summing over the shared steps. For this ordinary calculation one can negate or permute steps. Use sorted steps in $[0,128]$ with permutation weights and a factor of two per step other than 0 and 128.

The resulting upper bound is
$$
 B_d=(Q/q)^{d+1}\left(99(d+1)/B + R_d + C_d P_d^3\right).
$$
The two histograms are calculated over different sets of steps. In particular the step 128 is included only in the ordinary calculation.

## Finite arithmetic

[The counter](faces.cpp) updates the alternating sums as a basepoint advances, using the wrap positions of the shifted residues. In [each row](faces.log) the columns are the order, the sorted tuple count, the ordinary and high step masses, the ordinary hits, the matched lift count and the rejected count. The two step masses are $256^{d-1}$ and $128^{d-1}$. The last three counts use denominators equal to the corresponding step mass times $256^2$.

The ordinary histogram bins are at most 256. The lifted histogram has at most $256\cdot 2^7$ entries with multiplicity, so the sum of its squared bins is at most $2^{30}$. The total number of step tuples with weights is at most $2^{48}$. The largest permutation weight before signs is $6!$. The program uses unsigned 128-bit accumulators for the totals. [The exact check](bounds.py) computes all probability bounds as rational numbers.
