# Stronger low-side profile and a tail for the conditional mean

Keep the law and the chosen side B of [digits.md](digits.md). The following estimate uses the same cell, in the same three classes, with a sharper calculation. Write B̄ for the conditional expectation of B over the prospective L2 masks at a fixed reached L2 prefix. Use the low residue extension through failures. No opening is needed to define B or B̄.

For any weight between zero and one the raw integral of that weight times the **one-draw hinge** (B−t)₊, including reach through the raw L1 pass, is bounded by the following table. Each column header is t/224.

| Class | 0 | 1 | 4 | 9 | 16 | 25 | 36 | 49 | 64 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0, one to seven active B0 slices, off edge | 6906 | 6688 | 6069 | 5114 | 3919 | 2622 | 1398 | 454 | 0 |
| 1, eight active slices, any column | 7148 | 6930 | 6311 | 5358 | 4162 | 2854 | 1597 | 581 | 0 |
| 2, one to seven active slices, on edge | 7737 | 7519 | 6898 | 5936 | 4716 | 3357 | 2005 | 829 | 0 |

The edge set is j=384+3k for 0≤k<16. The displayed lines have nondecreasing slopes between −1 and 0, and extend to all nonnegative increasing convex tests by the same slope-jump construction as in [digits.md](digits.md). For selected earlier values with one raw L2 draw, multiply the integral bound by 1.003291. Selection is always unnormalized. The row of ceilings in 10⁻⁵ units in `conditional_check.log` may also be used at the nine knots directly.

The next table concerns the **conditional mean at a prefix**. It bounds the integral and second norm of (B̄−9632)₊, and the probability mass of B̄>9632. The two laws are the raw law through L1 and the reached law with L0 and L1 selection. Both include reach and any further restrictions on the left only. The probabilities are ordinary fractions.

| Class | Raw hinge | Raw norm | Raw mass | Reached hinge | Reached norm | Reached mass |
|---|---:|---:|---:|---:|---:|---:|
| 0 | 175 | 907 | 0.087768 | 176 | 909 | 0.088057 |
| 1 | 386 | 1346 | 0.140327 | 387 | 1349 | 0.140789 |
| 2 | 778 | 1913 | 0.274871 | 781 | 1916 | 0.275775 |

There are eight more centers in `conditional_check.log`. These estimates require no new structural test on the root. They bound a single chosen low side and cannot by themselves establish the response target.

## Count all odd packed inputs before the L2 support

At the chosen physical input cell let H count the odd entries among all 128 packed positions. Put T=(64−H)/64. Each shift or negacyclic wrap preserves H. Here H counts input parities, distinct from the number of odd coefficients actually touched in an L2 support. We first bound the conditional expectation of each hinge by an explicit function C_t(H). Let u=t/224.

For a single output coordinate, hold the other L2 masks fixed. The parity p of the resulting offset does not depend on the chosen block's L2 support. Also, even coefficients from the chosen support can contribute only an even offset. After exposing their signs, the remaining r odd coefficients are signed by r independent fair signs. Let G(p,u,r) be the largest **sum** of (d(z)²−u)₊ over their 2^r signs for any odd multiset of length r modulo 16 and any fixed offset of parity p. The array `parity_odd.json` uses absolute coefficients 1,3,5,7 after sign reversal. It is checked independently by binomial convolutions in `conditional_check.py`. The maximum over the two parities reproduces every old odd-sign entry.

Use the first four colex layers (n,h) equal to (126,31), (122,30), (121,29), (114,28). Here h positions are chosen uniformly among [0,n) and 31−h are forced outside. Let D be the number of odd inputs in the 128−n omitted positions at this shift. Write

$$
d_0=\max(0,H-n),\qquad d_1=\min(H,128-n).
$$

For each d in this interval define the layer sum

$$
A_{n,p}(d)=\max_f\sum_{j=0}^h
\binom{H-d}j\binom{n-H+d}{h-j}
2^{31-j-f}G(p,u,j+f),
$$

where max(0,d−(128−n−31+h))≤f≤min(d,31−h). This allows every possible number f of forced odd inputs. The formula is an upper bound for the unnormalized layer contribution. In particular there is no monotonicity assumption on G within a parity.

Use the common nonnegative slope σ_n given by the maximum over p and d>d₀ of (A_(n,p)(d)−A_(n,p)(d₀))/(d−d₀), together with zero. Each odd input is omitted for a consecutive cyclic run of 128−n output coordinates. Under weights w_i=2−1_(4 divides i), each such run has total weight at most 2(128−n)−floor((128−n)/4). Therefore the weighted average of D is bounded by

$$
m_n=\min\left(d_1,\ H[2(128-n)-\lfloor(128-n)/4\rfloor]/224\right).
$$

The offset parity can vary across output coordinates. At one coordinate it is common across layers. Take the maximum of the **sum** of the four base terms over p. Weight the omitted-position costs by their common slopes. Use the deterministic bound 64−u on the remaining supports. Jensen with the 224 total weight gives

$$
C_t(H)=\frac{224}{2^{129}}\left[
\max_p \sum_n A_{n,p}(d_0)
+\sum_n\sigma_n(m_n-d_0)
+2^{31}\left(2^{98}-\sum_n\binom nh\right)(64-u)\right].
$$

Here the endpoints and h vary with the layer in each sum. In accepted `Pool.ColexOffset`, apply `PooledCost.ColexOffset.fixed_offset` to weights w_i/224, base A_(n,p)(d₀), omitted D−d₀, budget m_n−d₀ and these slopes. This proves the averaging step. `fixed_parity.py` carries out the finite signs and layer operations exactly. We have E_masks[(B−t)₊]≤C_t(H) pointwise at the physical input. In particular B̄≤C₀(H).

## Moment bounds keeping the actual span of each parity label

Use the same full raw extension before L1 passage as in [digits.md](digits.md), where all Walsh estimates were taken after removing stops against nonnegative upper bounds. The identity T=128⁻¹ times the sum of the 128 parity signs expands T^r as a nonnegative weighted sum of Walsh characters. Equivalently sample r packed readouts with replacement and multiply their parity signs. This finite expansion never samples a replacement L2 mask.

A character has a subset of the 32 disjoint singleton groups and the 48 disjoint double-read groups with odd multiplicity. The singleton groups have four at each tap 0 through 7. Each double-read group spans taps a and a+4 for a in 0 through 3, twelve groups per a. These facts use the actual packing in `law/prefix.hpp`.

For a tap interval [u,v] let a be the number of singleton groups wholly in the interval and b the number of double-read groups wholly inside. These counts are 4 times the interval length and 12 times the positive part of its length minus four. The weight J_r(u,v) that every group outside the allowed list has even multiplicity is

$$
\frac{\sum_{i=0}^{32-a}\sum_{j=0}^{48-b}
\binom{32-a}i\binom{48-b}j(128-2i-4j)^r}
{2^{80-a-b}128^r}.
$$

To see this, assign independent fair formal signs to all excluded groups and +1 to each allowed group. Average the r-th power of the normalized signed count. Only monomials with all excluded exponents even remain. The empty-interval weight z_r is the contribution of the zero character. The weight of a nonempty character with **exact** extreme taps u and v is

$$
J_r(u,v)-J_r(u+1,v)-J_r(u,v-1)+J_r(u+1,v-1).
$$

This follows by deleting one endpoint at a time, using the empty interval whenever the lower endpoint exceeds the upper one. The identity uses the disjointness of the parity groups, so no other lane cancellations change the endpoints.

For each span use the bias calculation in [digits.md](digits.md) on the exact cyclic set of L shifts ending at s′ and extending downward. In each colex layer use its exact number of positions in [0,n). The earlier density ρ and the same bad mass enter once per nonzero character. The following choices bound all physical labels of this span.

* Class 0 uses the adjacent zero chunk. Take L=16, s′ equal to s+u or s+v modulo 128 as appropriate, bounding both choices and every multiple of eight for s.
* Class 1 uses L=16−v+u, s′=s+u and 16≤s≤104 in multiples of eight. For every k at least one of the first six chunks of the slot, indexed b=2,…,7, gives this s. They all use the same slot and physical side, including on the edge. For k=0,1 take a=2. For k=2 through 13 take a=0, and for k=14,15 take a=1. Only the bit chunk used in the proof changes.
* Class 2 uses L=16−v+u, s′=s+u modulo 128 and every multiple of eight for s.

Indeed a shift window starting at g=−u through g=15−v gives L consecutive distinct forms with the chosen first-tap lane as pivots. The longer window of class 0 uses the zero neighbor as before. In particular, the bias comparison uses the same one-slice marginal even when all eight slices are active.

Add z_r to the weighted nonzero-character bounds to get μ_r≥E[T^r] through r=12. `spancount.py` calculates these exact finite weights. `conditional_check.py` checks the interval weights a second way by counting how many excluded singleton and double-read groups have odd multiplicity after each successive read.

These bounds hold on the full extension at any fixed setup-independent L0 mask draw where the required root response is defined. To restrict later events, first dominate a nonnegative quantity by a polynomial on every outcome of this extension. Applying the moment ceilings directly after restricting individual odd powers would lose the sign information.

## Checking each raw integral

For each of the nine C_t and each center c, use the functions

$$
C_t(H),\qquad (C_0(H)-c)_+,\qquad (C_0(H)-c)_+^2,\qquad 1_{C_0(H)>c}.
$$

For each function F and class the file `conditional.json` supplies a polynomial P(T) of degree at most 12 majorizing F at all H=0,…,128. Coefficients are ordered by increasing degree and divided by 10⁹. Only the constant may be negative. `PooledCost.ColexOffset.restricted_power` bounds any restricted integral of this nonnegative F by P's constant plus its remaining coefficients times μ_r. The first table follows for one draw from the conditional hinge comparison. The second table uses B̄≤C₀(H). As in the first calculation, restore early selected mass at 1.003291 on the nonnegative bound. Taking a square root follows this multiplication. Do not replace B by B̄ inside a one-draw nonlinear price.

Run `python3 -B conditional_check.py` after `python3 -B coverage.py`. The latter also recomputes the polynomial recurrence used in the support calculation. The first checker uses exact arithmetic and verifies all 13,932 polynomial comparisons and 108 integrated prices. Optional regeneration uses `python3 -B fixed_parity.py` then `python3 -B conditional.py`. The floating simplex in the latter selects candidates only.

## A single penalty for a whole conditional profile

The preceding conditional estimate also permits the test function to depend on the full prefix, including the actual image price, before L2 masks. For example, let J be a fixed comparison variable with hinge values

$$
(6600,6382,5765,4818,3640,2375,1204,0)
$$

at thresholds 224 times (0,1,4,9,16,25,36,64). Interpolate linearly and take the slope jumps for its probability masses, with initial slope −1 and final slope 0. At each reached prefix there is a single R in [0,1] for this chosen cell such that for every nondecreasing convex f on [0,14336],

$$
\mathbb E_m f(B)\le (1-R)\mathbb E f(J)+R f(14336).
$$

In classes 0,1,2 respectively the reached integrals of R are at most 0.054710, 0.083888, 0.165982 and the reached second norms are at most 0.195000, 0.286567, 0.407304. For prefix-dependent f, one can thus bound the integrated extra term by the relevant second norm times the reached second norm of f(14336)−E f(J). No coupling of J to any other input is assumed.

Indeed let b_t be the displayed hinge values and use the conditional costs already proved. Take R=max(0,max_t (C_t(H)−b_t)/(14336−t−b_t)), omitting t=14336. The checker verifies R≤1 for all H. The proposed mixture covers every indicated hinge at the prefix. Convex interpolation of the true hinge on these intervals yields the same comparison for every threshold. This in turn proves the inequality for f by an increasing convex piecewise-linear majorant matching its values on the support of J and the upper endpoint. Use the earlier moment calculation for R and R². The check `python3 -B mixture.py` with `mixture.json` verifies all of these inequalities in exact arithmetic. Regenerate candidate polynomials with `python3 -B mixture.py --build`.

This is the line for cut 64 in `mixture.log`. Other lines use the same construction with b_t chosen as the ceiling of the largest C_t(H) for H at least the indicated cut. For cuts 32,40,48 also use the knot 224·49. The cut selects a comparison profile only. It does not impose any event on the masks.
