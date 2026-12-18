# Arbitrary support under a shared setup

Fix the root and query before the ideal setup and honest draws. Let $\mathcal C$ be the union of the following two conditions on the physical L3 input. Every occupied polynomial in either condition is $\pm X^u$ for $0\le u<128$.

* **Free shifts.** At most 179 occupied cells per full row and 198 in the last row. Choose every support, shift and sign freely, even as a function of setup.
* **Any support.** Prescribe one reference shift per cell before setup. In every row at most eleven occupied cells may use a different shift. The eleven cells can be chosen after seeing setup. No limit on the number of occupied cells. All signs and the full support may depend on setup.

Under the [direct ideal setup experiment](../extension/notes.md#model), the joint probability of reaching L3, satisfying $\mathcal C$ and failing either search (L3, or L4 if reached) is **below $2^{-170}$**. This includes inputs chosen through any earlier dependencies allowed in that experiment. The estimate is joint because we pay for a common exceptional setup set. It gives no estimate of the mass of $\mathcal C$ or of exhaustion conditional on being in it.

## Charge each row for its share of the response

In column $j$ let $n_j$ be the number of occupied cells and $L_j=12$ for $j<272$, $11$ otherwise. Every output coefficient has magnitude at most $n_j\le12$ so L3 always passes. The [column estimate](prefix.md#many-occupied-columns) gives
$$
 Z\le62\sum_j n_j^2\le\sum_i c_i,
 \qquad c_i=\sum_{j:\,s_{ij}\ne0}62L_j.
$$
This allocation gives each row its **own** setup test. For free shifts we simplify by using 744 for every occupied cell. In the other case use 744 for the first 272 columns and 682 for the remaining 240. This saves budget when the last row is short. [rowCost](AdmissionLaw.lean#L308) and [partitionCost](AdmissionLaw.lean#L318) check the accounting.

## One exceptional set for all possible rows

Write $T_i$ for the packed digit energy of the eight inner images of row $i$. First take independent uniform setup words at distinct addresses. Repeated addresses use the same word. For a single prescribed nonzero row with a monomial, each of its eight images is uniform by varying the corresponding entry in the matrix. The eight entries use distinct words. A zero row costs zero. The [digit bound](../extension/notes.md#a-digit-energy-tail) gives for $r>1$
$$
 \Pr[T_i+c_i>U_i]\le H(r)^{256}r^{7168-U_i} r^{c_i},\qquad
 H(r)=(2^{32}/q)^4 B_1(r)^6 B_2(r)^{18},\quad
 B_w(r)=\tfrac1{32}\sum_{v=-16}^{15}r^{wv^2}.
$$
For each possible row sum the right side. This is a union in the original setup space. The earlier observations and the identity of the actual row are never conditioned on. Distinct rows can have identical images.

For free shifts use $r=1.0046$, $U_i=1676400$. In a row of length $w$ with occupancy cap $a$ the sum of the last factors is bounded by
$$
 \sum_{k=1}^a\binom wk (256\,r^{744})^k.
$$
For any support use $r=1.0031$ and $U_i=1695000$ for a full row or 1472000 for the short row. Consider every vector of reference shifts changed at up to eleven positions, then independently allow zero and either sign as counting choices at each cell. The total weight is at most
$$
 \left(\sum_{k=0}^{11}\binom wk127^k\right)
 (1+2r^{744})^{272}(1+2r^{682})^{w-272}.
$$
Counting a row several times increases this bound. The [outward calculation](adaptive.py) rounds positive factors up on a $2^{-96}$ grid. Each entry below means an upper bound smaller than $2^{-b}$ for the existence of **any** row of that form at a particular row index with $T_i+c_i>U_i$.

| Row length | Free shifts, $b$ | Any support, $b$ |
|---:|---:|---:|
| 512 | 215 | 218 |
| 272 | 217 | 224 |

Even using only 206 bits, the union over 24 pairs of tests and indices costs less than $2^{-201}$. The [earlier change of measure](../extension/notes.md#transfer-to-the-ideal-setup-law) for at most $2^{23}$ distinct addresses, individual total variation at most $q/2^{64}$ and independent draws at those addresses gives a cost below $2^{-175}$ under the ideal paged law. This step cannot establish independence of deterministic expansion from a fixed seed.

## Final joint cost

Outside this exceptional set, on either whole-input condition,
$$
 T+Z\le\max(12\cdot1676400,\ 11\cdot1695000+1472000).
$$
Add 4,139,520 for all partials and 43,008 for arbitrary binary digits. [adaptiveBudget](AdmissionLaw.lean#L313) gives $E\le24300000$. The [exact check](adaptive.log) at this energy gives less than $2^{-173}$ L4 exhaustion on every such history. Adding the exceptional setup term gives less than $2^{-170}$. One cannot freely choose a different family at each row index using this maximum. The test covers either full family at once.
