# Certifying the matrix bound

## Integer calculation

The [sign argument](argument.md#a-finite-sign-bound) requires a positive definite $D=C-AA^T$ and an upper bound on $\log\det C-\log\det D$. We choose $C_{ii}=240000/w_i$. Everything below is performed on the input and supports. The sign values are used only in a separate replay of the observed energies.

For a given pair, [certificate.cpp](certificate.cpp) builds the lower triangle of $AA^T$ from 930 integer columns. Write $S=4096$ and $m=32$. The program builds a lower triangular integer matrix $L$ in row order. At $(i,j)$ compute
$$
 v=S^2(D_{ij}-m{\bf1}_{i=j})-\sum_{h<j}L_{ih}L_{jh}.
$$
On the diagonal require $v>0$ and set $L_{ii}=\lfloor\sqrt v\rfloor$. A floating square root only proposes the integer. The two exact consecutive-square comparisons must succeed. Off the diagonal truncate $v/L_{jj}$ toward zero. The program checks the remainder and the bound $|L_{ij}|\le490 S$.

The difference $S^2D-LL^T$ has diagonal at least $32 S^2$. Every off-diagonal entry has magnitude below $490 S$. Since $255\cdot490<32S$, the difference is a positive diagonal plus a sum of positive semidefinite rank-one forms. For each off-diagonal entry $b$ at $i<j$, subtract the outer product of $\sqrt{|b|}(e_i+\operatorname{sgn}(b)e_j)$. This removes both symmetric entries and subtracts $|b|$ from each associated diagonal. All remaining diagonals are positive. Factor them the same way on individual coordinates. This constructs the padding list after division by $S$. The triangular factor $L/S$ has positive diagonal. Hence $D$ is positive definite and
$$
 \log\det C-\log\det D
 \le \sum_i-\log\left(\frac{L_{ii}^2}{S^2 C_{ii}}\right).
$$

For each ratio $a_i$ round $1-a_i$ up to the next multiple $t_i$ of $10^{-6}$, leaving exact multiples alone. Require $0\le t_i<1$. Bound $-\log a_i$ by
$$
 f(t_i)=t_i+t_i^2/2+t_i^3/3+t_i^4/(4(1-t_i)).
$$
Indeed $f(t)+\log(1-t)$ starts at zero and its derivative is $t^4/[4(1-t)^2]$. Round each fee up to millionths and add. The result is the certified $k_r$ printed in millionths at the worst pair in each row of [results.tsv](results.tsv).

[certificateTail](LogBound.lean) proves the sign tail from a positive triangular factor, a list of rank-one corrections with the required identity, and the fee inequalities. [feeBound](LogBound.lean) proves the log comparison by differentiation. The construction of the correction list from integer remainders, the identification of the program arrays with the matrices, and the mapping to the actual protocol are written arguments. No claim is made that Lean executes or verifies the C++ or Python programs.

The integer limits are explicit. A Gram entry is at most $930\cdot16^2$ in absolute value. A signed raw coefficient has magnitude at most 14,880. The triangular recurrence uses signed 64-bit integers, bounded in magnitude by $256(490 S)^2+480000S^2$ before division. Fee numerators use signed 128-bit integers below $25(10^6)^4$. The denominator is at least $12(10^6)^2$. The rounded fees and their 256-term sum fit in signed 64-bit integers. Assertions stay enabled in the replay.

## Independent verification

[verify.py](verify.py) builds the columns again for the largest fee of each history by concatenating shifted slices. It also checks the colex ranks, all 4,096 balanced digit triples, the first-passing arithmetic, the 52nd moment comparison and a concentrated control. Its second determinant calculation uses integer Schur complements at scale $10^6$.

At a positive pivot $p$, form the exact Schur complement of the current integer matrix, round every entry down and subtract the remaining dimension from each diagonal. The difference between the exact complement and that next matrix is positive semidefinite by the same diagonal-dominance argument. Induction from the last positive pivot proves positivity and a determinant lower bound given by the product of pivots. Divide by the initial scaling and $\det C$. Multiply that lower bound on $\det D/\det C$ by the degree-240 Taylor polynomial of $e^{k_r}$ with rational coefficients. The product exceeds one in all 13 cases. This verifies the displayed log ceilings without evaluating a logarithm.

For a check on the choice of tail estimate, put $B=A^T W A$. Expansion in independent signs gives $\mathbb E Q=\operatorname{tr} B$ and
$$
 \operatorname{Var} Q=2\left(\operatorname{tr}(B^2)-\sum_i B_{ii}^2\right).
$$
Only matching unordered pairs of distinct signs survive in the variance. On pair 243 of the field fixture the mean is 13,995,546 and the variance is 1,640,381,167,600. The one-sided variance inequality gives an upper bound of about 0.006558 at 29,760,000 for this pair alone. The exponential calculation gives $e^{-26}$ at the same threshold. Neither quantity is an observed failure frequency.

The [input-only calculation](scores.py) sums squared physical entries by residue class and takes the least class per block. For each saved position it checks the resulting bound against the actual support multiplicities. The $53T_*$ threshold is at most 29,760,000 for 230 pairs of the single case, 130 left, 231 right and 179 at the edge. This gives 770 pairs at which the 998 charge is justified for any supports by the same tail argument. Only three of these thresholds improve on the determinant estimate for the recorded supports. In the moment-only column we used $53T_*$ for all 512 pairs with the neighboring middle charge, including where it exceeds the fixed threshold. Each of eight sparse cases then scores zero. The other five miss the mixed cutoff. The different columns compare sufficient conditions on the same inputs.

## A failing matrix test

There is a simple obstruction to extending the flat charge using just the digit alphabet. In each block use the same packed cell at both positions, with physical entries $-8$ on indices 0–15 and 64–79, zero elsewhere. These are the unpaired entries in [the inverse packing](../digits/observed.py). Choose support 0–30 in each mask. Every rotation keeps the nonzero entries away from the wrap. Each stacked column then has sum $-512$. On the all-ones vector,
$$
 {\bf1}^T D{\bf1}=160\cdot240000-930\cdot512^2<0.
$$
Taking opposite signs on each two consecutive blocks cancels the raw response at both positions. A failed matrix test need not imply large high digits. This is a synthetic input to the pair calculation. Its reachability as a recursive honest history has not been established. As a separate negative check, the C++ checker rejected this input at a nonpositive pivot. The field fixture reproduced its original pair records under the undefined behavior sanitizer.

## Scope of the replay

The matrix checker asserts that every saved pair meets the chosen fixed test. An input which fails that assertion stops the replay. The moment estimate in the theorem applies independently of this fixture requirement. The [replay](replay.sh) regenerates the earlier physical histories in a temporary directory, validates their source, witness and opening-basis hashes, and checks each pair against the actual three packed plane energies. [scores.py](scores.py) recomputes both plans using the same earlier offers and opening charges. The [hashes](hashes.tsv) pin all 512 rows per history, with zero-based pair, log ceiling in millionths, observed raw energy and low, middle and high energies. The [log](replay.log) reproduces the aggregate table. These are the same 13 diagnostic histories as before. They reuse a mask tape. The scale and charge choices were informed by these cases. They provide no estimate of the probability of bad prefixes or of the reliability of the concrete setup generator.

## Literature

The [Graphify records](graph.json) preserve the queries, frozen graph snapshot, paper identifiers, evidence pages, claim identifiers and PDF hashes. Each cited evidence page was checked against its hash-pinned PDF.

* [Akita, equations (326)–(328)](http://192.168.1.112:8765/v1/papers/2026/1983/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=170) models recursive response digits using a rounded Gaussian. The argument here bounds the high part using the actual integer rotation matrix and the actual digit map.
* [Succinct Shortness Check, p. 4](http://192.168.1.112:8765/v1/papers/2026/2146/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=4) studies sign-based concentration without a Gaussian heuristic. [Appendix A.3](http://192.168.1.112:8765/v1/papers/2026/2146/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=27) suggested checking which fourth-moment terms survive. We compute the sign variance directly because the same 930 signs occur in both halves and in every column.
* [Hsu, Kakade and Zhang, Theorem 1 and Remark 2](https://arxiv.org/pdf/1110.2842#page=3) motivate keeping the quadratic form of the underlying random vector. We use a finite sign induction with a log determinant so the estimate can be verified with integers.
* [Compact Lattice-Coded Kyber, p. 18](http://192.168.1.112:8765/v1/papers/2025/1583/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=18) uses an exponential bound followed by a union over groups. Its factorization across independent coordinates is unavailable here. [Conditional noncentral mixture, Section 4.2](http://192.168.1.112:8765/v1/papers/2026/1924/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=15) suggested isolating the conditioning variable before bounding a squared norm. We freeze the support and use a finite sign law, so no conditional Gaussian distribution is required.
* [Grand Danois, Lemma 2.5](http://192.168.1.112:8765/v1/papers/2026/1196/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=15) explicitly describes a heuristic for a matrix of independent entries. These negacyclic shifts share signs. [Jeon, Lee and Park, p. 1](http://192.168.1.112:8765/v1/papers/2021/048/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=1) obtain subgaussian output with a different gadget decomposition. Akita's existing balanced digits are deterministic once the response is known. We retain that rule.
