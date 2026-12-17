# Where a cap-only induction fails

This is a counterexample to a particular proof strategy. The example satisfies the displayed response, alphabet, packing and challenge constraints in a relaxation of two Akita transitions. It has no accompanying honest proof, setup, commitment or complete transcript. It does **not** establish failure of Akita.

The calculation uses the [30-variable fp32 dense profile](input/fp32_dense.aks), identified in the [catalog](../refs/schedule-catalog.tsv) as the 73,231-byte schedule. The labels L3, L4 and L5 are zero-based. See [the paper](https://eprint.iacr.org/2026/1983), equations (22), (41), (74) to (76), (329), (344) and (345). See also [the coordinate index](input/witness.rs#L363) and [the nonce predicate](input/fold_grind.rs#L454).

## Why the previous cap loses essential information

The L4 response has 32,768 coordinates and a cap of 776,026,197. The vector of all 32s fits this bound and the digit interval. Its balanced base-64 digits are $(-32,1)$. After complete degree-four trace packing the squared energy of the digits is $32768(7/4)1025=58,777,600$. The L5 cap of 1,457,283,367 gives a sufficient source budget of only 45,792,241 for a $1/40$ energy-pass guarantee via the [covariance estimate](../proof.md) and Markov. This comparison alone says nothing about the actual pass probability.

We also optimized the affine upper bound in (344) over all 4,096 two-digit words. For L4 the upper bound after rounding down is 33,830,168 **before** packing. A mixture of 3,836 copies of 96 and 28,932 of 160 attains 33,830,164. For L5 the corresponding bounds are 17,213,222 and 17,213,216. [history.py](history.py) verifies a supporting line against every word, and gives a matching fractional two-word mixture and an integral near-match. A better search for a slope cannot close the gap.

## Stronger result with a genuine challenge multiplication

Define the local model as follows.

1. Start with any L3 response fitting two balanced base-32 digits, arranged as 512 consecutive polynomials of degree below 128. Populate the Z portion of the next witness by decomposing each polynomial, low first. Set all auxiliary entries to zero.
2. Pack complete native blocks by (22) and use identity source encoding as in Section 4.5 for bounded sources. L4 has eight blocks of 256 positions with zero extension. Use independent uniform accepted challenges of weight 31, and require both the L4 interval and the L4 energy cap.
3. Form the L5 input by the same operation on the admitted L4 response with two base-64 digits. Again set all auxiliary entries to zero. The next level has seven blocks of 128 positions and uses weight-31 challenges.

The choice of order within each 128-element input to the trace map is specified by two banks of 16 consecutive four-coordinate vectors in [prefix.py](prefix.py). A different fixed permutation within a native polynomial can be accounted for by choosing the preimages of the same vectors in that ordering. This experiment uses the paper's packing equations. It has no dependency on a particular optimized kernel.

**Claim.** In this model there is a fixed L4 source for which a successful L4 response of positive probability makes the L5 energy predicate impossible.

### Constructing the admitted L4 response

Write $H_j(a,b)=(-1)^{\operatorname{popcount}(a\mathbin{\&}b)}$ on indices below $j$. Let $G_0,G_1$ be the length-16 Golay pair obtained from $(1),(1)$ by four repetitions of $(A,B)\mapsto(A\Vert B,A\Vert -B)$. For each $i<4$ and each $(h,p,q)\in[4]\times[8]\times[2]$, prescribe one of the 256 L4 response polynomials. Its eight logical coordinates per within-bank position $t<16$ are
$$ z_{i,h,p,q;j,t}=30 H_4(i,h) H_8(j,p) G_q(t),\qquad j=0,\ldots,7. $$
Indices 0 to 3 belong to bank A, the others to bank B. The ordering is lexicographic in $(i,h,p,q)$. All entries are $\pm30$, so the high digits vanish. Its squared energy is 29,491,200.

This vector can actually occur in the local multiplication. Use physical L4 source blocks $z/2,-z/2,0,\ldots,0$. To realize them in the Z portion, invert each trace map. Each physical entry is $\pm15$, so the unpaired inverse values are $\pm15$ and the paired ones, computed by half sums and differences, lie in $\{-15,0,15\}$. These all fit the L3 alphabet. Group successive inverse polynomials as low and high digits and reconstruct L3. It lies between $-495$ and $495$, inside $[-528,495]$. The rest of the L3 response can be zero. This construction fixes the source **before** any L4 challenge.

Two accepted challenges $x,y$ with $x-y=2$ as constant polynomial give the prescribed $z$. The complete nonzero coefficients of $x$ are recorded in [prefix.json](prefix.json). Flip its constant sign to get $y$. The integer test with four units of table error puts both strictly below even $(13\cdot 2^{48}-351)^2$. Their membership follows from the inner sandwich in [the covariance proof](../proof.md). The other challenges can take any accepted values. There is no field wrap.

### Why every next energy fails

The four active L5 blocks have 64 nonzero low polynomials each, interleaved with zero high polynomials. Let $P$ be the eight-by-eight matrix acting on $j$ from (22). Its rows are pairwise orthogonal with squared lengths $1,2,2,2,1,2,2,2$. Its action need not preserve length. The output in physical segment $u$ and site $t$ is
$$ 30 H_4(i,h)(P H_8)_{u,p}G_q(t). $$

Consider the columns obtained by all 128 negacyclic shifts of each active block's polynomials, flattened over the matching output positions. To compute their inner products, reduce two shifts to one relative shift, since the rotations are orthogonal. For any fixed pair of physical coefficient positions $(u,t)$ and $(u',t')$ its wrap sign is independent of $h,p,q$.

- Summing over $h$ gives $4$ times the indicator that the two source block indices agree.
- Summing over the **same slot index** $p$ gives $8(PP^\top)_{u,u'}$. Every cross-segment term vanishes individually, including when a shift splits one segment across two segments. No orthogonality of cyclically shifted Walsh rows is used.
- For relative shifts $s=1,\ldots,127$, within-segment terms can survive only for $s<16$ or $128-s<16$. They sum to the aperiodic autocorrelations at lag $s$ or $128-s$, with the wrap sign in the latter case. Summing over $q$ gives zero. The Golay recursion gives $|A+X^nB|^2+|A-X^nB|^2=2(|A|^2+|B|^2)$ on the unit circle, so every nonconstant Laurent coefficient vanishes.
- At zero shift in one block the energy is $30^2\cdot4\cdot8\cdot14\cdot32=12,902,400$. The factor 14 already counts the paired energy.

Thus the active Gram matrix is $12,902,400 I_{512}$. Every legal L5 challenge has energy 31. The energy of the entire L5 response must equal
$$ 12,902,400\cdot4\cdot31=1,599,897,600>1,457,283,367. $$
The largest possible absolute raw coefficient is at most $4\cdot31\cdot60=7440$, far below half the modulus. Centering cannot change the result. Other auxiliaries in a genuine execution could change this conclusion, including through cross terms.

[Transfer.lean](Transfer.lean) proves the implication from the Gram and challenge conditions to the strict inequality. The concrete Gram entries are checked by exact polynomial multiplication and independently by direct coefficient sums at every relative shift in [test_witness.py](test_witness.py). Changing a single input coefficient introduces a nonzero off-diagonal entry. Both methods detect it.

### Mass and limitations

Write $A$ for the accepted set, $C$ for the whole signed shell and $p$ for the L4 admission probability conditional on successful challenge construction. The bound in [prefix.json](prefix.json) gives $p>0.984$ for this fixed example by the [one-step calculation](analysis.md). The single exhibited ordered pair has probability $1/|A|^2\ge1/|C|^2$ before response selection. Conditional on eventual L4 success its probability is divided by $p$.

For the event $x-y=2$, fixing $x$ leaves at most one $y$ and requires $x_0=1$. Symmetry and the diagonal covariance bound give
$$ \Pr[x-y=2\mid\text{selected}]\le\frac{31.02821}{256\,|A|\,p}<2^{-131}. $$
This upper bound covers precisely this mechanism, without its negative counterpart or other causes. It is neither a bound on all failed histories nor a claim about the frequency of the chosen source. The positive-probability event shows why the universal quantifier in (340) matters.

The missing obligations include producing L3 from honest earlier stages, satisfying the joint correlations of the committed source, openings, matrix images and compression data with the actual setup and public transcript, and implementing the full random-oracle experiment. We have no proof the example is reachable. To prove the original stronger premise, one must use additional invariants. A different route would bound exceptional-prefix mass and explicitly add it to the paper's overall completeness budget.
