# Fewer losses on the no-early-source branch

For each request and ordinary query use the original fresh law of
`inactive/admission.md`. Write S for the first three passes and a for the
early activity count. With no change in the sampler, protocol or parameters,

    Pr[S, a = 0, p₃ < 1/40] < .276 · 2⁻¹³⁶.

This frees .716 · 2⁻¹³⁶ on the complementary branch in the fresh-to-reached
estimate of `ActivityLaw.lean`. The probability on that branch is still open.
The argument is a written proof with an arithmetic check. It uses only
existing unconditional and one-image Fourier tables. The new rotation
[table](../l3/rotation.md) is independent of this result.

Use the entire argument and exclusions of `inactive/admission.md`, except
for the following changes. The zero, impossible and at-least-three-packet
cases need no change. In the two-packet case let ν be the same restricted
law multiplied by 2¹²⁸, with mass at most one. Choose the same list of paid
images for the fixed input. Before normalizing on any bad event, discard
E₁ of `l3/spectrum1.md` on every paid image plane with nonzero multiplier
row. Here zero means a zero multiplier, not a product that happens to
vanish. The test may be applied on the same nonnegative marginal
comparison used for the grid cutoff. The multiplier is held on that
comparison, which permits separating the zero case. The union costs at
most 1.0001 · 800 · 2⁻³⁴ in ν. No joint law of different groups is needed.

Retain the grid truncation at 7100 for paid image planes. For each paid
plane with a zero multiplier use the deterministic surrogate energy 4500
in the price. Its contribution to the original column energy is zero.
For a column with n paid images use the old U of `l3/fourier.txt` if n=0,
and the old C of `l3/pairprice.txt` if n>0. Allow an additional .00005 in
the average price. Indeed, if some paid multiplier is nonzero, that plane
passed the one-image test, and increasing the other zero energies can
only increase C. If n>0 and all paid multipliers vanish, the true energy
with the original binary allowance is at most 8·14336+224. There are six
response cells, and every layout in `inactive/bands.py` has at most two
unpaid images and openings combined in each such column. With prices
in billionths the exact check is

    max (U[i] − C[i+90]) = 49064  for 0 ≤ i ≤ ceil((8·14336+224)/50).

Hence even one 4500 surrogate suffices. The spectral test is never
asserted on a zero multiplier.

Suppose the surviving bad event has ν-mass at least 1/1152. Replace 304
by 1152 in all conditional norm bounds from `inactive/cellcaps.py`.
Use the two convex majorants computed separately, with the same
per-column controls, image and opening split, and logarithmic rates as
the original argument. The modified conditional mean price must exceed
.975 − .00005 on the bad event.

To justify the deterministic surrogates in the moment calculation, fix
one paid image group. Each scalar charge is a nondecreasing convex
function of the plane energy before the final upward rounding, because
it is a positive multiple of a maximum of lines of nonnegative slope at
an affine argument. Exponentiating at positive rate preserves these
properties. For a single uniform packed grid-plane energy X, exact digit
counts give

    E[X | X≤7100] ≥ 4500,    Pr[X≤7100]⁸⁰ ≥ .999998.

Jensen therefore bounds the exponential of the charge at 4500 by the
truncated grid expectation divided by Pr[X≤7100]. The same conclusion
holds with the upward roundings in the checker. Use the exact affine
argument at 4500 first and round up after passing to the grid. In fact
the programmed integer ceiling is exact on this argument since
4500−5320 is even. No independence assumption on actual products is
added. There are at most 80 such positions per group and every grid
comparison already costs at most 1.0001. Thus EX=10416 and EZ=15111 in
units of 1/1024 bits cover

    log₂(1152 · 1.0001 / .999998),    log₂(24 · 1152 · 1.0001).

The same choices of controls and grouping work without a surrogate
opening change. The check enumerates all 2225 lists with these constants.
The maximum at G=(1016,1022), h=0, list index 1 is

    24729657236749 / (50·10⁹·512) + .00005 < .966053 < .975.

This contradicts the lower bound. Adding all original exclusions and the
new spectral fee gives a cost below .287 · 2⁻¹³⁶.

## Refining the raw-slot exclusion

Of the 48 nonbinary L1 slots in `inactive/pairgap.md`, 22 are exactly the
eleven raw slots from each of the two active T₀ packets. For one such
packet use its separate comparison to the centered 32-bit grid in
`inactive/rawlaw.md` at density ρ²⁰⁴⁸, ρ=2³²/(2³²−99). Fix an L1
support. Each output uses 31 different physical entries of that slot,
since its mask acts by the distinct displacements 16i modulo 2048.
The top radix-eight digits have magnitude ≤2. Every other entry of
magnitude four must be a lower digit equal to −4. Those lower digits
are independent on the single packet grid even when two of them come
from different planes of the same word. A nonzero high digit requires
at least 120 out of the absolute maximum 124. Thus at least 27 of the 31
physical entries must have magnitude four. Ignoring signs gives the
per-output bound ρ²⁰⁴⁸ binom(31,27) 8⁻²⁷. Earlier successes may be
dropped on this nonnegative estimate and the fresh support is independent
of the setup. Distinct raw packets need no joint distribution.

For exactly these 22·2048 terms replace 2⁻³⁰ by this smaller bound in
the original union. The resulting cost is <.275517 · 2⁻¹³⁶. The k≥3
packet cost 2⁻¹⁴³ is smaller. This proves the stated uniform bound.

After the component checks in [admission](admission.md), run the
`inactive_spectral` section of [replay.py](../replay.py) or from this directory use

    PYTHONPATH="../universal:../l3" python3 -B spectraladmission.py
