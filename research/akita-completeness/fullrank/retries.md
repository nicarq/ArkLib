# Combining energy and exhaustion before taking a tail

[Result](argument.md) · [Rational calculation](universal.py) · [Lean inequality](Envelope.lean)

## Assumptions and layout

Fix the L4 input before any of its nonce attempts. The [schedule checks](../extension/bounds.py) give eight rows with 256 positions of 128 physical coefficients. The first $512\cdot2+7(12+12\cdot8)=1780$ live polynomials are response, partial and image digits. The remaining $24576/128=192$ live polynomials are the negative-binary payload, as in the [independent replay](../independent/README.md) and [layout](../extension/notes.md#admission-and-retries). The last row starts at 1,792 and contains 180 binary polynomials followed by zeros. Twelve binary polynomials occur earlier and can be included in the larger cap.

Under [packing](../independent/sources/akita-types/src/field_reduction.rs#L362) 32 entries remain single and 48 pairs use sum and difference, up to sign and permutation. With logical magnitude at most 16 a polynomial has squared energy at most $32\cdot16^2+48\cdot4\cdot16^2=57344$ and physical magnitude at most 32. The last row has logical magnitude at most one, physical magnitude at most two and energy per polynomial at most $224\le256$. No unwrapped response approaches $q/2$.

Use independent fresh nonce attempts conditional on this input. Conditional on nondepletion of the pool, the eight weight-31 signed challenges are independent uniform filtered draws. Use [the earlier covariance calculation](../proof.md), antipodal symmetry, accepted fraction $\alpha\ge12/25$ on the uniform shell and second-moment operator bound $\rho/128$ with $\rho=31.02821$. The [pool bound](../extension/notes.md#admission-and-retries) is $2^{-79}$ per attempt. These inputs remain assumptions of the new derivation.

## A smaller encoding charge

Set $r=1.0213$, $c(m)=(r^m+r^{-m})/2$. For position $j$, let $e_j$ be its energy across just the first seven polynomials. Thus $e_j\le L=7\cdot57344$ and $\sum e_j\le E$.

For each output coefficient the unfiltered signed-sampling moment of one challenge acting on $x$ is the normalized elementary symmetric polynomial of order 31 in $c(x_i)$. By Maclaurin's inequality this is bounded by the arithmetic mean to power 31. The nonnegative series gives $c(v)\le1+v^2(c(32)-1)/32^2$ for $|v|\le32$. By AM–GM across the seven blocks the product is at most
$$
 f(e_j)=(1+a e_j)^{217},\qquad
 a=(c(32)-1)/(32^2\cdot 7\cdot128).
$$
Condition those seven blocks on acceptance at cost $\alpha^{-7}$. Convexity on $[0,L]$ and the energy sum give $\sum_j f(e_j)\le256+E(f(L)-1)/L$.

For the last challenge work directly in its filtered law. The relevant signed scalar $X$ obeys $|X|\le62$, $\mathbb E X^2\le256\rho/128$ and $X\overset d=-X$ even when earlier bits have any joint law. Thus
$$
 \mathbb E r^{\pm X}=\mathbb E c(X)
 \le H=1+\frac{256\rho}{128}\frac{c(62)-1}{62^2}.
$$
This step uses independence of the fresh challenge from the fixed input. It needs no filter penalty for this last challenge. Sum the exponential bounds over the 128 rotations, all positions and the two excluded tails (first excluded positive 2016, negative $-2081$). At $E\le E_*=24980000$ this gives
$$
 q_{\rm enc}\le128(r^{-2016}+r^{-2081})H\alpha^{-7}
  [256+E_*(f(L)-1)/L]\le0.001126939 .
$$
The [old expression](../single/admission.py) paid the acceptance loss eight times.

## Charging retries against the same exponential moment

For squared response energy $Y$ the covariance assumption gives $\mathbb E Y\le \rho E$ at every such input. Let $p$ be the failure probability of one attempt, $S=776026197$ and $a_0=\rho/S$. Markov and a union bound for coefficient encoding and pool depletion give, for $E\le E_*$,
$$
 p\le a_0 E+0.001126939+2^{-79}\le1+a_0(E-E_*).
$$
The second inequality has slack greater than $0.0000863$. For $0\le t\le0.000163<4096a_0$,
$$
 p^{4096}\le\exp(4096a_0(E-E_*))\le\exp(t(E-E_*)).
$$
For $E>E_*$ the final right side is at least one. This is why the exponential moment already being integrated across the L3 candidates can pay the actual conditional L4 failure probability, even for an input just above the former cutoff. See [AkitaEnvelope.integrateRetries](Envelope.lean) for the unconditional algebraic implication given the one-attempt bound. No new randomness or comparison of two Gram matrices is used.

## Comparison with a two-threshold calculation

A separate [certificate](grid.json) retains $F_4\le20500000$ in the [earlier Cantelli test](../single/admission.md). For $E\le24950000$ the per-attempt pass probability is at least .029. Through 24980000 it is at least .006. With joint tails $v_1,v_2$ above those energies, L4 exhaustion costs at most $.971^{4096}+.994^{4096}v_1+v_2$. This gives 173 bits at the 1.1 billion full-rank example. The direct calculation above gives 174 and drops the $F_4$ test. Each calculation uses its own predeclared tilts.
