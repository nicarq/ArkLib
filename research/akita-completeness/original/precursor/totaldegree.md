# Total tilt for the fifth-stage range estimate

**Which hypothesis does this eliminate?** Any proof using the later comparison for [columns5](columns5.md) need only provide the even-column joint moment bounds of [joint](joint.md) on monomials of total order at most 60, with the total of the 64 response tilt parameters at most .00132. The same target range allowance .528·2⁻¹³³ holds. This restriction on required moments does not by itself remove a rank test.

Keep the original observation order and all prices through the conditional T₄ low grid. For each even column k let vₖ=L₂ₖ/p, with p=.02812 and the prices of joint. Let vₒ be the sum on odd columns divided by p. Write v=vₒ+Σₖvₖ and B=114. For any integer 1≤d≤60 the exhaustion probability on the same good event is at most

    exp(−B) Σ_{j<d} (B v)^j/j! + v^d.

For v≤1 use the admission estimate and B≤4096·.9927p, then bound every term of order at least d in the exponential series by its coefficient times v^d. For v>1 the last term suffices.

For a monomial in this expansion integrate T₄ first. Conditional on the earlier data, the odd-column sum uses disjoint low digits from all even factors. The original pass and odd energy restrictions at this point give the uniform conditional L⁶⁰ bound .00027/p. At odd order h use (.00027/p)^h by monotonicity of norms, including one for h=0. This costs no response tilt. Charge the odd energy exception exactly once as in [lastcells](lastcells.md). After this uniform estimate apply all the same positive relaxations as in joint.

At every tabulated positive even-column order r keep only prices with slope s≤22r in millionths, including any opening cost. Take the minimum as in joint. Use one at order zero. If a required order i is between two tabulated orders, interpolate the **conditional T₄ moment** before estimating T₃. The estimates in [joint](joint.md#smoothing-with-the-remaining-t₄-cells) are of the form constant times exp(s Σknown e), so Hölder gives the interpolated exponent and constant in the log. The resulting tilt is at most 22i. Hence the total is at most 1320 millionths.

For the numerical price of this interpolated tilt one may interpolate the two complete column prices in the log. More explicitly, on each reserved-row branch, any scalar positive exponential moment at an interpolated tilt is bounded by the geometric interpolation of its bounds at the two endpoints. For an opening row with three simultaneous tilts, apply Hölder to the convex combination of the endpoint triples with product interpolation weights. The endpoint bounds of joint are products over planes, so these interpolate separately. The response calculation has one tilt per participating column, also interpolated separately. Thus the endpoint computations supply numerical envelopes at the actual intermediate tilts. The earlier joint bound need only hold at the actual tilts. If using a comparison available only on the original tabulated order vectors, one can instead interpolate the full joint moments at a total tilt at most .001474. Indeed intersect the product of the order intervals with the plane fixing the sum of the orders. At a vertex at most one order is between endpoints. Round that last coordinate by interpolation too. Since the largest gap between table orders is eight and the sum is integral, the rounded sum grows by at most seven.

At a fixed ceiling, layout and bad-mask class let Mₖ(i) denote the resulting positive upper factors for order i and use the odd factor above as an extra column. Compute the polynomial

    Y(z) = ∏ₖ Σ_{i=0}^{60} Mₖ(i) B^i z^i/i!   modulo z^61.

By the multinomial theorem the conditional price is bounded by the minimum of one and, over d=1,…,60,

    exp(−B) Σ_{i<d} [z^i]Y + d!/B^d [z^d]Y.

The ceiling and layout are known before the T₃ comparison. The same uniform overhead 225 includes selection, field densities and plane charges at zero. Apply [lastcells.py](lastcells.py) with exactly the original X tails, removed values, Boolean faces and odd exception. [totaldegree.py](totaldegree.py) rounds the positive polynomial products upward at scale 10¹¹⁰. It gives a total range price below .300·2⁻¹³³ including exceptions. Use the same generated histogram and setup checks as for the columns5 replay.
