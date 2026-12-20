# Two-digit counts for four and five groups

Use the digit-cube notation of [the first bound](cubes.md). For $d=4,5$ and 512 target words, the mean absolute bias before selecting a target is below $2^{-200}$ and $2^{-122}$ respectively. These are scalar phases, one octet per word.

## Compatible wraps

Put $A=256$, $B=16^6$, $Q=AB$ and $q=Q-99$. Pad the $d+1$ independent field inputs to independent words in $[0,Q)$, incurring $(Q/q)^{d+1}$. Write $x_i=Bv_i+t_i$. Discard any $t_i>B-100$ at cost at most $99(d+1)/B$ under padding. The remaining inputs are less than $q$.

For each vertex $S\subseteq\{1,\ldots,d\}$ include input zero as well as $S$. Put $j=|S|$ and let $w_S$ be the quotient when the sum of these $j+1$ inputs is divided by $q$. The canonical representative equals
$$
 B R_S+\sum_i t_i+99(1+w_S),\qquad R_S=\sum_i v_i-Aw_S.
$$
Since $0\le w_S\le j$, the trailing part belongs to $[0,(j+1)B)$. Consequently $-j\le R_S\le A-1$. If every digit ties, the alternating sum of the canonical representatives is zero as an integer. All additive input terms cancel, so the alternating sums of $w_S$ and $R_S$ are both zero.

Given the high inputs $v_i$, list all possible lifts $R_S$ of their vertex residue modulo $A$ to $[-j,A-1]$ with zero alternating sum. Each candidate specifies all wraps. Its six low digits have additive input terms and fixed vertex offsets. Split these six digits into three pairs. For each pair, after revealing the previous pairs, the input residues modulo 256 are still independent uniform. Drop the discarded-input restriction before this bound. The pair of vertex digits is an ordinary base-16 decomposition of a translated input sum modulo 256. The mixed Gowers reflection inequality in residualrank/cubes.md applied to both digit frequencies bounds the pair success probability by $P_d$, the ordinary probability of both digit ties in a cube modulo 256. A fixed candidate therefore costs at most $P_d^3$.

## The mean list length

Let $C_{d,j}$ denote the expected number of zero-alternating-sum lifts if **every** vertex may use $[-j,A-1]$. Write the alternating equality by averaging the corresponding character over an integer modulus larger than $2^{d-1}(A+5)$. At frequency $\theta$ the vertex function on a residue $z$ is
$$
 g_{j,\theta}(z)=\sum_{-j\le u<A,\ u\equiv z\bmod A} \exp(2\pi i\theta u).
$$
Use the normalized frequency including the modulus in $\theta$. Reflect the mixed cube by repeated Cauchy–Schwarz. Its absolute value is at most the geometric mean over vertices of the diagonal $M_d(g_{j,\theta})$ for their respective $j$. The arithmetic mean bounds this geometric mean. Average over frequencies. This gives a mean list length at most
$$
 C_d=2^{-d}\sum_{j=0}^d \binom dj C_{d,j}.
$$
No independence between vertex wraps enters this argument. The single-word tie probability is bounded by
$$
 B_d^*=(Q/q)^{d+1}\left(99(d+1)/B+C_d P_d^3\right).
$$

## Finite counts

Fix the first $d-1$ steps over the group of order 256. The two opposite faces in the last direction have independent basepoints. For each basepoint make a histogram of the alternating sum on that face. Summing squares gives the number of full cubes with zero alternating sum, including any multiplicities from lifts. Sum over the first $d-1$ steps and divide by $256^{d+1}$. Permuting the steps or replacing any by its negative preserves this number after a basepoint translation and possible reflection. Enumerate only nondecreasing tuples in $[0,128]$, with the exact permutation and sign weights.

For $C_{d,j}$, the unlifted alternating sum on a face is a multiple of 256. If $u$ positive and $t$ negative positions can be lowered by 256, the shift in units of 256 takes values $t-i$ with multiplicity $\binom{u+t}i$. For $P_d$ record both the unlifted sum and the alternating sum of the lowest hexadecimal digits. Equality of these two quantities is equivalent to equality of both digits. [hist.cpp](hist.cpp) and [direct.cpp](direct.cpp) compute these histograms by two implementations. Their outputs [agree](direct.log). Rows 0 to 5 are the numerators of $C_{d,j}$ and row 6 gives $P_d$.

[wrap_bound.py](wrap_bound.py) checks the [rational bounds](wrap_bound.log). With the target-selection rule of [cubes.md](cubes.md), the fourth-order estimate remains below $2^{-135}$ for up to $180\cdot2^{512}$ target choices. The fifth-order estimate remains below $2^{-121}$ for 198 choices.

Run `bash interiors/check.sh` from the research directory to compare both implementations and check the bounds.
