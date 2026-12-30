# The least charge achievable in (45)

Take [the stock layout and budget](mask_bands.md) and the
original fresh history d. Fix the graph and all of the
coverage and residual bookkeeping. For any two columns let

    Hᵢⱼ(d) = 1{Rᵢ(d) + Rⱼ(d) ≥ 58302}.

Write H for the expected sum of Hᵢⱼ over enabled ordered
edges. At **every rank** this is the infimum of (45) over
admissible parts and weights. In particular, for any b,

    there are parts and weights with total charge < b
        if and only if H < b.                                     (49)

The integer threshold matters. Energies 29150 and 29152
hit 58302 but their ceilings only sum to 1167. This is an
arithmetic distinction. No attainability claim is needed.

## Proof and endpoint

On a hit the layout implies t ≤ L, even with an upper
endpoint for B. Both arguments to the minimum in (45) then
pay at least the hit mass in that part. This proves the
lower bound even after arbitrary refinements.

For the converse use exact B and t = (58302−B)₊. For ε > 0
choose the strictly increasing function

    w(l) = 1{t ≤ l} + ε l.

At 0 < t ≤ 57344 the denominator is 1+ε t. The weight after
normalization is at most Hᵢⱼ + 57344 ε. The two endpoint rules
obey the same inequality. Thus the total is at most

    H + 512² · 57344 ε.

For example ε = 2⁻²⁰⁰ leaves less than 2⁻¹⁶⁶ additive error.
For an arbitrary positive margin b−H divide that margin by
512² · 57344 + 1. The proof uses the original submass of
each edge. It does not estimate that mass by multiplying
independent probabilities.

For the non-strict budget b = 2⁻¹³⁸, H > b is impossible to
finance. If H = b, every part must attain its lower bound.
With exact B and 0 < t ≤ 57344, this happens precisely if
there are no enabled misses, or every enabled miss has L = 0
and every enabled hit has L = t, up to null sets. Indeed the
mass term has excess exactly the miss mass. In the other term
the excess is positive on each miss with L > 0 and on each
hit with L > t, by strict increase. The two endpoint cases
always attain the bound. Check this criterion on the actual
parts used. If arbitrary refinements are allowed one may split
off the hits. No attainment at equality is assumed in (49).

[The private Lean checks](BandScope.lean.in) prove the lower
bound for any layout in `raw_floor`, the upper bound in
`raw_ceiling` and the equivalence for an exact layout in
`strict_band_fit`. The endpoint analysis above is written
mathematics. These results eliminate the search for a moment
function. They do not supply a bound on H.

## Which histories need a graph?

Keep q₀ fixed, including the old charge for histories without
a certificate. Let D be the set where the profile bill of (18)
exceeds q₀. On D the [existing implication](residual.md#how-much-of-the-joint-mask-law-is-needed)
requires nonempty rows, monotonicity, (25), and the actual
miss of the direct price limit. Outside D the bill is
already paid. For any such graph the following suffices.

    E [1_D ∑ᵢ ∑_{j∈Nᵢ} Hᵢⱼ] < 2⁻¹³⁸.                            (50)

In `equation_eighteen_of_joint_count` the private Lean proof
uses the original graph on D and no enabled edges elsewhere,
constructs weights satisfying (45) via (49), and applies
`equation_eighteen_of_bands` with the same nonnegative q₀ and
**the original (33)**. This is an accounting choice on a
complete history. The prover and verifier make no new decision.
There is no conditioning on D or substitution of independent
setup, masks or first-passing nonces. It remains necessary to
bound (50) on the shared law. Neither (33) nor a field of
`Retained.Estimates` is discharged here.

If an earlier graph is required, one can keep all edges
throughout its original certified part and count them on
that entire part. That is a stronger requirement. Another
option is to choose its neighbors earlier and count them only
on D via this implication. Do not use the cost of a later
choice as an upper bound on an earlier one.

## The two graph choices

For each row i let Aᵢ be the finite family of nonempty subsets
of the other indices that pass (25). Use the prescribed W
and T throughout. For nonnegative costs vᵢⱼ write

    M(v) = ∑ᵢ min_{N∈Aᵢ} ∑_{j∈N} vᵢⱼ.

The family is nonempty on every required history by the old
certificate. All rows are independent **choices**, even though
their costs are dependent random variables. The objective and
tests separate by row, so choosing the first minimum in each
row attains M. With D fixed the exact minimum of (50)'s left
side for history-dependent graphs is E[1_D M(Hᵢⱼ)]. If the
choice is based on an earlier observation U fixing W, T and
the families, it is E M(E[1_D Hᵢⱼ | U]). Use zero on parts
where D is empty and no certificate is needed. For ungated
earlier graphs replace D by the whole original certified part.
The minimum of a mean can exceed the mean of the minima.

On D, M(Hᵢⱼ) is at least one by `pair_forced`. Thus for the
post-proposal version, Pr[D] ≤ 2⁻¹³⁸ is necessary even if the
uncovered price on D is tiny. Larger multiplicities must be
paid too. This pinpoints a cost of (45) that is absent from
the original expected price in (18).

## Exact reduced trials

[The checker](band_fit.py) uses the same 625 laws as
[the moment experiment](mask_bands.md#comparison-on-reduced-laws).
On the original low and upper energies at threshold 17 the
jump bound holds at slopes 2⁻¹⁰, 2⁻⁶⁴ and 2⁻²⁰⁰. Each actual
charge still strictly exceeds its infimum.

For a graph experiment let (x,y) be uniform modulo five and
(u,v) its affine image with translation (1,2). Take columns
twice the old energy on (x,y), (u,v), (x,u), (y,v), so a
column can itself exceed s = 16. Use Wⱼ(z) = (z+j)², j from
0 through 3, T = 650. This gives 72 admissible directed graphs.
Use the whole law or just its price misses as the gate.
Every row minimum was checked against exhaustive graph search.
Totals below sum ordered hit counts over all laws and draws
in the indicated class. The last column counts laws with a
strict gain from later selection.

| Rank | Gate | Draws in gate | Complete | Earlier | Later | Gains |
|---|---|---:|---:|---:|---:|---:|
| 0 | all | 25 | 280 | 181 | 181 | 0 |
| 1 | all | 3600 | 31980 | 20720 | 19944 | 120 |
| 2 | all | 12000 | 101040 | 65672 | 62400 | 480 |
| 0 | misses | 25 | 280 | 181 | 181 | 0 |
| 1 | misses | 2620 | 28520 | 18608 | 18404 | 104 |
| 2 | misses | 8080 | 87200 | 57072 | 56240 | 424 |

This tests the two orders of optimization and averaging. It
provides no bound on Akita's probability. The [actual stock
obstruction](band_edges.md) already shows why paying a fixed
graph on every certified history can fail.
