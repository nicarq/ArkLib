# Paying for energy and encoding on the same L4 nonce

## Sampling law

Follow the [layout and packing derivation](../fullrank/retries.md#assumptions-and-layout). The legal physical input consists of eight rows $s_i$ of 256 positions of length 128, with zero padding. There are 1,780 main ring entries with logical digits in $[-16,15]$, followed by 192 binary entries and 76 zero entries. Row seven contains only binary data or zeros. The [packing map](../independent/sources/akita-types/src/field_reduction.rs#L362) is a signed rearrangement of 32 singles and 48 sum-and-difference pairs. Thus each main entry has norm squared at most 57,344, and a binary one at most 224. Write $E=\sum_i\|s_i\|^2$. We analyze the unwrapped integer response $z=\sum_i c_i s_i$ in $X^{128}+1$. Its coordinates have magnitude at most $8\cdot31\cdot32<q/2$, with $q=2^{32}-99$.

One attempt draws eight independent weight-31 signed masks conditional on [pool success](../extension/notes.md#admission-and-retries). Each accepted value is uniform on the rounded acceptance set $A$ by the [stream law](../refs/stream.rs#L17). On the full unfiltered shell, use
$$
 I=\{c:\rho(c)<13-351\cdot2^{-48}\},\qquad
 O=\{c:\rho(c)\le13\}
$$
where $\rho$ is the maximum modulus on odd 256th roots of unity. We rely on the [integer filter sandwich and Chebyshev certificate](../proof.md#why-the-papers-inputs-satisfy-the-assumptions) giving $I\subseteq A\subseteq O$ and inner mass at least $\alpha=12/25$. By [the annulus estimate](../annulus.md), $O\setminus I$ has mass at most 64 times the [one-frequency bound](../results/bounds.json). Thus $|I|/|A|\ge1-0.00091$. We keep only the event that the pool succeeds and all eight masks lie in $I$. Its probability is at least
$$
 g=0.9927 \le (1-2^{-79})(1-0.00091)^8.
$$
All remaining one-attempt calculations are conditional on this event. The masks are now independent uniform on $I$. By the [signed permutation argument](../proof.md#why-the-outer-family-is-exactly-isotropic), also valid with a strict threshold, their means are zero and second-moment matrices are exactly $\lambda\,\mathrm{Id}$ for $\lambda=31/128$. This restriction avoids assuming the rounded filter itself is invariant.

## A count at the mean

Let $Y=\|z\|^2$, $S=776026197$. Fix an arbitrary tuple in $I^8$. For odd $u=1,3,\ldots,127$ and three-bit $t$ replace each mask by
$$
 (-1)^{\langle i,t\rangle}c_i(X^u).
$$
Every one of the 512 maps permutes $I^8$. Odd substitution preserves the signed shell and permutes odd frequencies. Row sign changes preserve all moduli. Average $Y$ first over $t$. The orthogonal signs remove cross terms between rows. For any odd frequency $k$, the residues $uk$ run through all 64 conjugate pairs exactly once. Each mask is real with 31 unit entries, so Parseval gives mean squared modulus 31 over those pairs. Applied at every position this gives **exactly** $31E$ for the average of the 512 energies. [Integer checks](checks.py) also verify the cancellation of every nonconstant symmetric autocorrelation term modulo $X^{128}+1$.

When $31E\le S$ at least one transform passes the energy test. Sum this fact over all starting tuples and use bijectivity. Coincident transform outputs count with multiplicity in both sums. With Markov this gives
$$
 p_Y=\Pr_I(Y\le S)\ \ge\ \max\{1/512,\ 1-31E/S\}.
$$
The value $E_*=\lfloor S/31\rfloor=25033103$ leaves four units of slack. [averagedFloor](AdmissionLaw.lean#L277) proves the counting and retry implication assuming the transformation average, finite law and single-attempt inequality. [A separate bound](cut.md) also works for some $31E>S$.

## The encoding charge

Two balanced radix-64 digits allow $[-2080,2015]$. At one output scalar write the response as $D+X$, using the first seven rows and the final row respectively. The final row is independent of the other masks, symmetric, $|X|\le62$, $\mathbb E X^2\le224\lambda$ and $\mathbb E|X|\le8$. For either excluded threshold $U$ majorize the positive tail by $(D+X-h)_+/(U-h)$ with $h<U$. Symmetry gives the negative tail at $U=2081$.

Because the hinge is nonnegative, removing the inner conditioning on the first seven rows costs at most $\alpha^{-7}$. Its expectation is convex separately in every logical digit. Enlarge each logical interval to $[-16,16]$ and successively move to an endpoint that does not decrease the expectation. At any vertex each packed entry has 48 magnitudes 32, 32 magnitudes 16 and 48 zeros. Signed permutations leave the uniform shell unchanged. Hence in units of 16 the one-row count polynomial is
$$
 [t^{31}](1+t(z^2+z^{-2}))^{48}
 (1+t(z+z^{-1}))^{32}(1+2t)^{48}.
$$
Divide by $\binom{128}{31}2^{31}$ and take its seventh power. Write $p_j$ for the resulting distribution. With $d=16j-h$,
$$
 \mathbb E(d+X)_+=d_++\tfrac12\mathbb E(|X|-|d|)_+.
$$
At zero bound the second term by four. For $0<|d|<62$ use $224\lambda/(8|d|)$ by $(x-2|d|)^2\ge0$. Outside this interval it vanishes for $|d|\ge62$. Use $(U,h)=(2016,1968),(2081,2032)$, sum over $j$ and apply the penalties and a union over all 128 output scalars. This gives a constant ceiling $H$ per position, with $256H<0.000548083$.

For the first seven rows let $e$ be their total energy at one position. Use the [elementary symmetric mean bound](../fullrank/retries.md#a-smaller-encoding-charge) with $r=1.0238$, $C(k)=(r^k+r^{-k})/2$. The second ceiling for that position is $c(1+me)^{217}$ where
$$
 m=\frac{C(32)-1}{32^2\cdot7\cdot128},\qquad
 c=\frac{128(r^{-2016}+r^{-2081})}{\alpha^7}
 \left(1+224\lambda\frac{C(62)-1}{62^2}\right).
$$
[Exact rationals](encoding.py) round $c,m,H$ upwards on a $2^{-96}$ grid and check $c(1+mb)^{217}\le H$ at $b=361267$. Convexity up to $b$ and the hinge cap thereafter bound each position by $c+(H-c)e/b$. Since the sum of these $e$ is at most $E$,
$$
 \epsilon(E)=\min\{256H,\ 256c+(H-c)E/b\}
$$
bounds the probability of **any** overflow. The [calculated upper bound](encoding.log) at $E_*$ is $148352/10^9$. No independence between coordinates or between overflow and energy was used.

## Retrying and integrating

The one-attempt pass probability is at least $g(p_Y-\epsilon(E))_+$. Raise the complementary probability to 4,096 at the fixed input before averaging over histories. With $1/512$ the [Lean squaring proof](AdmissionLaw.lean#L141) gives at most $646/10^6$. The [integer comparison](checks.py) checks the sharper $2^{-170}$ boundary at 24,314,375 using the mean bound. It also checks the next integer misses that particular certificate.

For integration use $\epsilon(E_*)\le0.000149=e_0$. For $v=1-31E/S\ge0$ the single-pass lower bound is at least $g(1-512e_0)v$. The exponential bound $1-x\le e^{-x}$ gives an exhaustion ceiling $\exp(t(E-25033103))$ for $0\le t\le0.000150$.

A second ceiling works with the old tilt range. For failure probability $q_0$ and $s=0.0036$, [tilted](AdmissionLaw.lean#L163) gives
$$
 q_0^{4096}\le\exp\left(4096\,\frac{s^2-(1-q_0)}{1-s}\right).
$$
At $E\le25029000$ substitute $1-q_0\ge g(v-e_0)$. [prices.py](prices.py) checks $31\cdot25029000\le S(1-e_0-s^2/g)$ and $4096g\cdot31/[S(1-s)]\ge0.000163$. Thus $\exp(t(E-25029000))$ works for $0\le t\le0.000163$. Above each center its respective ceiling is trivial. No previous root-specific moment integration is assumed here.
