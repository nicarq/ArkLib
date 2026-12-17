# Reducing the fresh-digit requirement at L3 and L4

Private mathematical draft, 15 December 2026. The [30-variable fp32 dense schedule](../witness/input/fp32_dense.aks) still has the [same 73,231-byte proof](../refs.md). We use the existing challenges and nonce counts. All the tests in this document are conditions in a proof by cases. The prover and verifier do nothing extra.

## Result and limits

The target is the average over honest histories in [Akita, Theorem 10.9](https://eprint.iacr.org/2026/1983#page=73). Fix the root and opening point independently of the setup. Use the [same shared setup, ideal oracle and one-draw model](../carry/argument.md) as before. The bounds below are probabilities of **reaching a certified class and failing**. Dividing by the probability of the class could invalidate them.

For each of the following predeclared classes the L4 exhaustion contribution is below $2^{-170}$ with the conditions below. Classes using the histogram also include the L3 exhaustion event within that histogram. This is a separate guarantee per class. It does not cover an arbitrary union of adaptively chosen certificates.

| Fresh logical inputs per position | How they occur in S3 | L3 histogram needed for this L4 result | Other conditions |
|---|---|---|---|
| Two | Two anchor rows, arbitrary additional linear copies including cancellations | No | T3 groups, partial and high-digit budget |
| One | Used through at least seven unit multipliers per position | Yes | Same |
| One | Used through at least eight unit multipliers per position | No | Same |
| One | One or two nonzero rows of signed shifts of the same digits | Automatic | No Gram test. One row requires no T3 rank. Two rows allow up to 160 missing T3 coordinates |
| One | One unmixed anchor plus other fixed rows, or six or more copies | Varies | Separate [few-row tests](small.md) |

The first line reduces the sufficient comparison from three complete fresh L3 rows to two. In terms of complete T2 images, the counts are 192 and 128. Each T2 image supplies eight 128-digit polynomials. One free row takes 64 images. The numbers are sufficient layouts. They are not a dimension-only test. The [previous 70-image construction](../joint/rows.md) does not automatically meet the one-row hypotheses. The remaining offsets, location and actual coupling among the rows matter.

## Distribution hypothesis

In the uniform setup one-draw experiment require the earlier subdistribution of labels $w$ and the relevant S3 data to be dominated by the assembly below. Its measure is
$$
  (2^{32}/q)^{32768}\nu(dw)
     \prod_{j=0}^{511}\prod_{a=1}^n \mathrm{Unif}([-8,7]^{128})(dx_{ja}),\qquad q=2^{32}-99 .
$$
Here $n$ is one or two. The labels fix offsets, maps and row indices before the reference digits or candidate challenges are drawn. The domination must include the labels used to partition the challenge events. Labels of actual paths are assigned before the L3 candidate and may be extended arbitrarily on other paths. An independent refinement of those labels is allowed. A sufficient construction uses the [earlier affine and compression tests](../compression/argument.md) and 16,384 or 8,192 uniform field scalars. The digit injection costs less than the single density allowance above. All 512 positions may have different maps. The same challenge tuple is used for all of them.

Let $\psi$ be [the unnormalized tensor packing](../independent/sources/akita-types/src/field_reduction.rs#L362). At one position use the following model for residues in $R=(\mathbb Z/32)[X]/(X^{128}+1)$.
$$
 z=a+\sum_{\ell=1}^n G_\ell\psi x_\ell.
$$
The offset $a$ may depend on the labels and all challenges. It may not depend on the free digits. Products are negacyclic convolutions.

* In the two-input case each input has one distinct anchor row with coefficient one, or a signed monomial, and the other input absent. The other ten rows may use arbitrary fixed convolutional combinations. Fixing only their challenges at this position gives $G_\ell=C_{i_\ell}+B_\ell$ up to a signed rotation of the fresh challenge. Both shifts may be even or odd. The two anchors retain independent challenge draws. An unmixed single input uses $G=C_i$ up to signed rotation.
* In the repeated case $G=B+\sum_{i=1}^k V_i C_i$ where $V_i$ are fixed convolution units modulo two. Their binary coefficient weight is odd. They are also units modulo four and modulo 32. Any remaining challenge contributions to $G$ can be fixed in $B$. No stochastic independence of copied **rows** is used. Independence of their **challenge draws** is essential. Equality of T3 products, low matrix rank or a row repeated somewhere in the witness does not alone imply this model.

The actual [challenge stream](../refs/stream.rs#L10) selects a weight-31 support with point masses at most $2^{-98}$, then 31 independent signs. Work before selection. Under the [histogram test](../joint/admission.md) the first successful tuple costs a factor at most 26, otherwise 4,096 by summation. Earlier first successes cost at most 1.009. No step treats a selected challenge as an independent draw.

## Bounding a fixed sparse Fourier character

Use the [earlier four-moment argument](../joint/argument.md). At one position let $X$ be the centered low energy. Its absolute bound is $M=38192$ and the total low energy is $U=9805824+\sum_j X_j$. The error in moment $r$ divided by $M^r$ is bounded by the mean absolute character over $r$ random sites with mass at most $p=1/112$ and independent frequencies with law $\alpha(h)=1/(341\sin^2(\pi h/32))$ for $h=1,\ldots,31$. Delete the zero accumulated character, which gives the uniform reference moment exactly.

For a nonzero accumulated frequency $t$ on at most four sites put $s=\min_i v_2(t_i)$, $t'=t/2^s$, $D=t'\bmod2$ and $m=v_{X+1}(D)$. Zero entries have infinite valuation. For one effective challenge set $H=G^\top t'$. Transposition reverses the multiplier and is a ring automorphism on the multiplier. A digit character vanishes at any nonzero even frequency modulo 32 and has magnitude at most $\rho=319/500$ at an odd one.

We use an elementary lifting fact in $R$. Write $\pi=X+1$. Then $\pi^{128}=2u$ with $u$ a unit. Indeed all intermediate binomial coefficients are even and the middle one is the only one congruent to 2 modulo four. Thus $u\bmod2=X^{64}$. An element nonzero modulo two with valuation $m$ is $\pi^m$ times a unit. To see this, lift its binary factorization and write the remainder as $2v=\pi^{128}u^{-1}v$. The remaining factor is still a unit since it evaluates to one modulo $(2,\pi)$. In particular $t'$ divides 2. If $H$ is divisible by $2^d$, $G$ is divisible by $2^{d-1}$ for $1\le d\le5$. Modulo four the kernel of multiplying by $t'$ has exactly $2^m$ elements. Every kernel member is even by the same argument, and division by two leaves the binary kernel of dimension $m$.

### Odd characters, signs and packing

When $s=0$, two odd physical entries on one Hadamard pair give two even outputs, at least one nonzero, killing the character. One odd physical entry on a pair gives two odd logical entries. A singleton gives one. Count one per odd singleton and two per occupied pair to obtain $w$. The absolute character is at most $\rho^w$. Outside the corresponding $w$ physical slots, survival forces $H$ to vanish modulo 16 by inverting the singleton or multiplying the Hadamard equations by the transpose. In particular it vanishes there modulo four. If $w=0$ then $G$ vanishes modulo eight.

For a shifted anchor with its support fixed, flipping one sign adds twice a signed cyclic shift of $D$ to $H$ modulo four. Put $l=128-m$. Any $l$ consecutive cyclic shifts form a basis of the ideal of $D$ modulo two, since the annihilator is generated by $(X+1)^l$. Some such window contains at least $\lceil31l/128\rceil$ selected indices by averaging. In the same ideal, any $l$ consecutive **output coordinates** determine a codeword. Rotate the missing coordinates into a polynomial of degree below $m$, which cannot be a nonzero multiple of $(X+1)^m$. A subspace supported on $w$ given output sites thus has dimension at most $\lfloor wl/128\rfloor$, choosing a window with minimum intersection. The probability of satisfying the fixed affine sign constraints outside those sites is at most $2^{-R}$ where
$$
 R=\max(0,\lceil31l/128\rceil-\lfloor wl/128\rfloor).
$$
This argument never treats different collisions as independent.

The [packing enumerator](packed.py) counts only parity patterns with no doubly odd pair. Split indices into 16 lanes $j+16h$, $0\le h<8$. The singletons are $h=0,4$ and the three pairs are $(1,7),(2,6),(3,5)$. Write $m=16a+r$. Expand each lane polynomial about $Y=1$ for $Y=X^{16}$. Since $Y+1=(X+1)^{16}$ modulo two, exact valuation $m$ requires every lane to have valuation at least $a$ and the 16 flags for valuation exactly $a$ to have valuation $r$. Lower lane powers cannot cancel across lanes because their flag polynomials have degree below 16. Multiply the two possible lane weight polynomials with multiplicities given by the [binary enumerator](../joint/support.py). An odd effective mask preserves valuation $m$. An even one gives any larger valuation or zero.

For a fixed allowed parity the earlier [fiber count](../joint/argument.md) bounds the number of possible anchor supports by
$$
 F_m=\min(2^m,244263468539790\cdot2^{\max(m-64,0)}).
$$
Multiply by the sign probability and $2^{-98}$. Convolve these counts for different anchors, using the sum of the $w$ values. If that sum is zero, at most one full signed challenge per anchor is possible, since $G=0$ modulo four identifies its support and signs. A single unshifted anchor with singleton $D$ also has at least 31 surviving odd factors or the character dies.

### Repeated input in several rows

For the repeated case it suffices to bound the largest atom of $G$ modulo four. Upper bound the count of tuples giving any atom by allowing the entire shell for each challenge, retaining the actual denominator $2^{129k}$. This comparison is on nonnegative counts, **before** the Fourier transform. It gives
$$
 p_k=4^{-128}\sum_{a+b+c=128}\binom{128}{a,b,c}2^c
 \left|\frac{[z^{31}]\,(1+z)^a(1-z)^b}{2^{98}}\right|^k .
$$
For a frequency with $a$ zeros, $b$ twos and $c$ odd entries, the sign average of a selected coordinate is respectively $1,-1,0$. An odd coordinate need not be selected. Fourier inversion, the triangle inequality and Hölder give the formula since each $V_i^\top$ permutes the frequency space. The arbitrary translation drops out. The [binary analogue](copylaw.py) $p'_k$ uses the two frequencies, no $c$ and normalizer $2^{-128}$. These are upper bounds, including the loss for replacing the truncated shell. [Exact sums](spectrum.py) give $p_6<2^{-202}$, $p_7<2^{-211}$ and $p_8<2^{-219}$.

For each allowed parity pattern of weight $w>0$, $H$ has at most $2^w$ possible lifts modulo four, since every other coordinate must vanish there. The kernel bound gives probability at most $2^{m+w}p_k$. At $w=0$ use just $p_k$. No density assumption on the full law modulo 32 is needed.

### Even characters and collisions of sampled output sites

For $s>0$ survival requires $\psi^\top H=0$ modulo $2^{5-s}$. When $s<4$ any odd effective mask makes this impossible. When $s=4$ and $m=0$, any odd mask makes the binary weight odd, impossible in the packing kernel. Otherwise use the following counts, with independent multiplication for two shifted anchors.

| $s$ | Necessary condition | Upper bound per shifted anchor | Upper bound for a repeated input |
|---|---|---|---|
| 1 | $H=0$ modulo eight, so $G=0$ modulo four | $2^{-129}$ | $p_k$ |
| 2 | $H=0$ modulo four, so $G$ is even | $2^{-98}$, improved to $2^{-129}$ for $m=0$ | $\min(p'_k,2^mp_k)$, or $p_k$ for $m=0$ |
| 3 | $H$ even, $H/2$ in binary packing kernel | $F_m2^{-98}$ | $\min(2^{m+48}p_k,2^mp'_k)$ |
| 4 | Binary $H$ in the 48-dimensional packing kernel | $2^{48}F_m2^{-98}$ | $2^{m+48}p'_k$ |

All entries may be capped at one. For $s=3$ and singleton $D$, the support is determined, and the 31 sign flips of the anchor move $H/2$ modulo two on 31 distinct coordinates. A packing kernel vector there can use at most 15 full pairs. This costs at least another 16 bits. The bound $2^{-114}$ is used only for a singleton, never for an arbitrary odd triple.

The [frequency calculation](strata.py) groups coincident sites by partitions of the $r$ labeled draws. For a block of size $h$, compute the probability its frequency sum is divisible by $2^v$ by averaging
$$
 \left(\frac{2(16-\min(j,32-j))^2-171}{341}\right)^h
$$
over the $2^v$ multiples of $32/2^v$ including zero. This is character orthogonality applied to the Fourier transform of $\alpha$. Successive differences give the exact valuation law. For $a$ distinct blocks the coincidence cost is at most $p^{r-a}$ by fixing the first draw in each. If $d$ blocks achieve the minimum nonzero valuation, their parity set is $D$. Odd $d$ forces $m=0$. For even $d$ charge at most $d!p^d E_{128,m}(d)$ for that valuation, dropping other distinctness constraints after bounding the repeats. Exclude the all-zero frequency.
