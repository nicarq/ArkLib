# A reachable low-admission prefix in the ideal experiment

Research draft, 15 December 2026. This argument concerns a particular later fold in the [pinned fp32 dense schedule](../witness/input/fp32_dense.aks) under the paper's honest random-oracle model. A [separate result](sparse.md) bounds the contribution of a class of rare histories to average failure.

## What this claims

Take the 30-variable single-polynomial row with the geometry checked in [forward.py](forward.py). Use the direct transitions indicated by its single-group layouts, the bounded identity source map and trace map of Sections 3.1 and 4.5 of [Akita](https://eprint.iacr.org/2026/1983). Here L0 is the root. Use the paper's field-valued challenge support, including zero, the coefficient-indexed full-support ideal setup, and fresh fold sampler tapes. If the admission benchmark is $1/40$ at L4, a uniform bound at that value for **every** honest prefix fails in this model. The concrete exhibit admits with probability **below 0.019204** at that prefix, conditional on successful sampling of the L4 challenges. This bound uses the published Table 12 mass alone.

This is a second construction at a different level. Reachability of the [earlier exact L5 example](../witness/obstruction.md) is unresolved. A small positive-probability event does not refute the averaged Theorem 10.9. The [planner](../refs/response_model.rs#L32) obtains its $1/40$ energy argument **conditional on a source envelope**. This example puts pressure on promoting the envelope to a uniform guarantee. The paper's (340) uses a variable target. The calculation uses a particular repository schedule and target. It makes no claim about every parameter set or a claim the paper itself proves incorrectly.

No concrete hash seed or serialized proof has been found. The experiment uses the support of a finite ideal tape. It does not predict how often the profile fails in use. The reasoning about the entire protocol still needs external review, particularly the match between paper and implementation.

## Source of the prescribed tape

The [fixed root and coins](coins.json) contain the entire sparse input, all nonzero setup entries by **global scalar index**, and the exceptions to the default challenge signs. Unlisted coefficients are zero. The [address search](plan.py) led to [this plan](plan.json). The search can be discarded once the data are fixed. The checker accepts no per-matrix setup overrides.

- Set the root opening point to the zero Boolean point and claim the value zero. The root has 14 nonzero coefficients. The first two root blocks each use positions 129, 308, 65, 423, 9 and 393 with constant coefficients 4, 512, 512, 8388608, 512 and 8388608 respectively. Blocks 224 and 992 each use the constant 1 at position 460. All other coordinates vanish. Fix these numbers before drawing the setup or any challenge.
- Specify the one setup vector by (35). The 12,297 nonzero scalar values of [coins.json](coins.json) are a finite possible outcome. Section 4.3 models distinct setup coefficient addresses by the random oracle. Each marginal has positive support at every field element since $q2^{-w}<1/q$ for $q=2^{32}-99$ and $w\ge64$. Independence of the setup addresses gives positive probability for the whole finite specification, however small. No dependence of the root choice on a realized setup is required.
- Use the first nonce at each of L0 through L3. Use support positions 0 through 30 of magnitude one, and additionally 31 through 40 of magnitude two at L0. Entries are positive unless a sign exception is specified. A negated vector has every sign reversed. A vector marked flip_except_first has all except its constant sign reversed. These are all unfiltered coefficient-route stages. The supports have colex rank zero even under the [truncated stream convention](../refs/stream.rs#L10). With a successful first attempt, no earlier rejection history needs to be specified.
- The prescribed stage-2 sum-check endpoints $r_2$ and tensor-reduction points are zero. By Figure 4 and (125) the direct outgoing ordinary point is $r_2$. In the tensor step choose the row batch point zero. As $\beta_0=1$, the incoming zero tail gives $A_0(w)=\mathrm{eq}(0,w)$ and every other component zero. Thus $A_\eta(0)=1$. The nonzero final-factor test passes. At the root and through L3 all active positions are nonzero, so (57) or (66) gives zero partials for the zero position selector. The L4 tensor factor also passes before its nonce, irrespective of the L4 witness contents. The honest equations hold for the supplied coins by Section 10.2 and Lemma 10.7. Any required proof-of-work successes can occur on the first trial. Only finitely many labels need constraints. The proof assumes their prescribed public coins have joint support as in the paper.

## Checking the witness construction

The shape and digit addresses are from (41), (44), (73) to (76), (346) and (347). The checker uses one global coefficient map and **computes forward from the root**. It recomputes all relevant matrix products. At L3 it stops after the main digits because every possible compression suffix is covered in the probability proof.

| Level | Nonzero incoming physical scalar entries | Nonzero response entries | Nonzero inner-image entries | Nonzero output digits before packing, excluding any L3 suffix |
|---|---:|---:|---:|---:|
| L0 | 14 | 6 | 2 | 8 |
| L1 | 8 | 2 | 4 | 6 |
| L2 | 6 | 186 | 6 | 192 |
| L3 | 330 | 948 | 12,288 | 74,910 |

At L0 the two equal main blocks fold by the constant polynomial 2 and each active source digit is 4, giving response 8. In base 8 this gives low digit zero and digit 1 on the next plane. The two remaining blocks have opposite challenges and equal nonzero inner images. Their response cancels. The L1 construction combines two constant-difference pairs and two opposite pairs. In both levels the only positions with nonzero response have zero inner columns. The nonzero inner-image terms cancel as formal polynomials, including before reduction by the negacyclic modulus. Fold evaluation has zero partials and zero contraction. The entire B contribution on active digits is zero term by term and the opening and compression maps have zero input. Thus the quotient rows have zero quotients. The negative binary encoding of zero is all zero.

At L2 the six impulses occur at distinct block and position pairs $(1,464),(7,752),(15,619),(21,235),(24,913),(29,17)$. Their A images have one constant 1 in rows 4, 9, 8, 7, 8, 6 respectively. Their B, opening and compression images are zero. L2 and L3 use the quotient-free route. The six L2 responses and six inner images place one packed ring element in each of the twelve L3 blocks at different positions. These are units. Their inverses are computed and checked by multiplication over the actual ring. No assumption that this quotient ring is a field is needed.

For a block with unique occupied position $j$ and source $u$, choose the global entries corresponding to $A_3[r,j]$ to be $t_{r}u^{-1}$. The six lower base-32 digits of each target scalar are predetermined values in $\{-16,15\}$, with top digit zero. SHAKE256 is used here as a reproducible way to choose a fixed sign pattern. The exact tape contains the resulting entries. The checker re-evaluates every earlier read against the same global vector. No setup slot is changed during an execution. The largest L3 response magnitude is 32, within the 2-digit interval $[-528,495]$.

[forward.py](forward.py) synthesizes the coins and evaluates the known portion of the L4 input. [check.py](check.py) reads just the coins for its forward evaluation, reconstructs the digits by a bias formula and implements trace packing by the embedding's monomials, including negative exponents. It compares the output digest and correlations against the first computation only afterwards. The digest in [check.json](check.json) matches [forward.json](forward.json). These calculations use neither sampled success rates nor an actual production prover.

## Bounding L4 admission without evaluating the compression suffix

The L3 output, in native polynomials of 128 coefficients, is 1,024 Z, 84 E and 672 T, followed by 192 binary or alignment polynomials. L4 uses eight blocks of width 256. Retain output positions 0 through 243 in *every* block. The first seven retained block inputs are then completely known. The remaining input can use at most 180 binary polynomials after padding. Projection removes 12 complete output polynomials, so a passing full response also passes the projected energy test. This is applied before discarding any cross term.

Let $x=\sum_{i=0}^6 L_i c_i$ be the contribution of the first seven inputs, $y=L_7 c_7$ the last, $V=[L_0|\cdots|L_6]$ and $G=V^\top V$. Freeze the prior prefix including all compression digits. The fresh challenges are independent uniform draws on the accepted family, conditional on tuple construction, as in (73). Equation (22) bounds the last source energy by $180\cdot128\cdot2=46080$. The maximum magnitude before centering is at most $8\cdot31\cdot32<q/2$.

Write $E_i$ for the known projected source energies. The shift calculations give

| Quantity | Exact value or indicated upper bound |
|---|---:|
| $E=\sum E_i$ | 30,141,300 |
| $O=\sum_i\|G_{ii}-E_i I\|_F^2$ | 237,056,455,022,848 |
| $C=\sum_{i<j}\|G_{ij}\|_F^2$ | 142,158,655,307,520 |
| $\|V\|_{\rm op}^2\le\max E_i+\sqrt{O+2C}$, rounded up | 34,097,478 |

Let $\alpha=12/25$, a lower bound on accepted fraction from [Table 12](../refs/akita.pdf#page=155), and $\lambda=31/(128\alpha)$. For the unfiltered diagonal terms $D_i=c_i^\top G_{ii}c_i$, their means are $31E_i$ and the sum of variances is $D=2(31)(30)O/(128\cdot127)$ by independent signs and sampling without replacement. The indicator density of acceptance has variance at most $1/\alpha-1$. Thus each diagonal mean can drop by at most $\sqrt{(1/\alpha-1)\operatorname{Var}(D_i)}$. Cauchy–Schwarz across the seven terms gives total loss at most $\sqrt{7(1/\alpha-1)D}$. The sum of conditional diagonal variances is at most $D/\alpha$ by comparison around the old means. The accepted covariance is at most $\lambda I$ by discarding nonnegative terms on the full shell. This argument uses no annulus calculation.

Set $U=\|x\|^2+2\langle x,y\rangle$. By independent block signs, the unordered-pair cross terms are centered and mutually uncorrelated, and uncorrelated with the diagonal terms. For each pair their variance is at most $4\lambda^2\|G_{ij}\|_F^2$. Also $\|V^\top L_7\|_F^2\le\|V\|_{\rm op}^2(128)(46080)$. Consequently
$$
\mathbb E U\ge31E-\sqrt{7(1/\alpha-1)D}\ge920038436,
$$
$$
\operatorname{Var}U\le D/\alpha+4\lambda^2(C+34097478\cdot128\cdot46080)\le406067858766634.
$$
Pass implies $U\le\|x+y\|^2\le776026197$. Cantelli's inequality at distance $920038436-776026197$ gives probability at most
$$
\frac{406067858766634}{21145592840559755}<0.019204<1/40.
$$
Even granting perfect challenge construction, the conditional probability of exhausting 4,096 independent attempts here is greater than $(1-0.019204)^{4096}>2^{-115}$. This statement is conditional on this fixed exceptional prefix.

[Exhaustion.lean](Exhaustion.lean) checks the finite lower-tail argument and the numeric implication given these moment bounds. It does not verify the witness/image calculation. [forward.json](forward.json) includes a stronger estimate using the earlier covariance work, but the displayed conclusion stands on the simpler argument.

## The original L5 example, with arbitrary auxiliary entries

If that exact L4 response is reached, its first four L5 input blocks are exactly the 512 Z polynomials. Write their response as $Vc$ with $V^\top V=aI$, $a=12,902,400$. Its energy exceeds the cap by $\Delta=142,614,233$. The other three blocks have separate challenges. Freeze their contribution $y$ and let $t=\|y\|^2$. If $t=0$ admission is impossible. Otherwise it requires
$$ -\langle c,V^\top y\rangle\ge(\Delta+t)/2,\qquad \|V^\top y\|^2\le at. $$
For the full signed shell the scalar moment generating function along any vector $v$ is bounded by $\prod_j[1+(31/128)(\cosh(sv_j)-1)]$ by subset expansion. The inequality $1+(\cosh u-1)/3\le e^{u^2/6}$ follows coefficientwise from $6^k k!\le3(2k)!$ for $k\ge1$, with equality at 1 and 2 and increasing right-to-left ratio thereafter. The four-block unfiltered Chernoff bound is at most $\exp(-3(\Delta+t)^2/(8at))\le\exp(-3\Delta/(2a))$. Conditioning those four independent blocks on acceptance costs at most $\alpha^{-4}$. [rare.py](rare.py) bounds the result by $1.187\cdot10^{-6}$ per attempt and less than 0.004862 for **any** success in 4,096 attempts. All legal auxiliary values are covered, assuming the same block layout and no wrap. This is conditional on reaching the specified response. It does not establish that it occurs.
