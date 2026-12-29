# The raw high-energy bins need no lift

Use the unmodified ideal experiment in original/Challenge.lean, StockSource.lean and StockFold.lean, at every fixed native input, query and returned root proposal. This removes the weak lift and native surjectivity from the X₁ energy and operator tests and the entire **high Z₁** bin in original/universal/rawcaps.md. It also removes the repeated-block restriction from that high comparison in earlytrace.md. It provides no conditional grid for low/middle digits and no T₁ image comparison. The event is on the actual setup. It is not an event estimated after conditioning on a setup prefix.

Use the notation there. The two bounds

    tr(AᵀA) ≤ 128 · 1,250,000,000,
    ‖A‖² ≤ 52,100,000,000

hold simultaneously outside mass less than 2⁻¹⁸⁰. Here A maps the 110 prospective L1 masks to the actual unrounded width-2048 response, with weights √wᵢ on the output. Consequently, outside the same exception, at fixed X₁ the probability on passage of the H energy exceeding hbound(k) of rawcaps.py is at most exp(−k) on the fresh proposal. For the first-passing event include 1.000000002 from carry/argument.md once. This H estimate can be imposed first on bounded events and does not require independence from other screens. It does not transfer a nonconstant indicator through a later change of measure.

## Single native product

By the two-sign injectivity proof of original/universal/marginal.md every active T₀ product is individually uniform over the 2048-word field grid. Inactive products are zero. The raw strip consists of 1024 consecutive eleven-slot packets starting at slot 16768. Each packet is the digits of one T₀ product grouped into eight strings of eleven planes of 256 words. In any calculation on one active packet, dominate the law by the full centered 32-bit grid at cost η²⁰⁴⁸ < 1.001, with η=2³²/q. The first ten digits of each word are then independent uniform letters in [−4,3]. Conditional on them the highest digit is an independent uniform four-way lift translated to have mean ±1/2. All words are independent within this one packet. The sole averaging principle across packets will be the pointwise inequality

    exp(Σᵢ gᵢ /1024) ≤ Σᵢ exp(gᵢ)/1024.

For energy, each packet has ten low planes with 5120 weight-one and 15360 weight-two letters total, and highest-plane energy at most 4·3584. Chernoff at .008 on the average packet with the preceding inequality shows a tail <2⁻³⁰⁰ above 245000. All remaining 66·256 slots have absolute entries ≤4. This gives the advertised trace because the stride 16 preserves w and a single impulse permutes the entries up to signs.

## Simultaneous frequency estimate

At one odd frequency r up to conjugacy, form the unnormalized length-128 evaluation of each lane in the packet. Each slot has 16 lanes at fixed residue modulo 16. Sum squared magnitudes with weights w as in rawcaps. The total over all slots of X₁ is an upper bound for the squared frequency-block operator by Frobenius.

Split each highest letter into its conditional mean and centered part. Remove its mean for now. The resulting packet has independent entries because the conditional centered law of all the highest letters is fixed. The centered lower letters, sums of three independent signs at scales 1/2,1,2, have proxy 21/4, also valid for the centered highest letters. The mean vector is −1/2 on the lower letters and zero elsewhere. For the weighted lane evaluations as complex numbers with real and imaginary coordinates the proxy operator and trace are bounded by

    V=2·64·21/4=672,   T=11·28·128·21/4=308 V.

Indeed the real and imaginary Fourier rows are orthogonal with squared norm 64. Each mean evaluation has magnitude at most 1/(2 sin(π/256)) by projecting on any real direction and summing absolute cosines over the 128 antipodal representatives. For a complete lower slot let m be its mean evaluation and let m₀,…,m₇ be the contributions from its consecutive sixteen-tap chunks. Eight of the eleven slots lose one chunk each through the removed highest planes. The lost chunk labels are (10+11i) mod 8 for 0≤i<8, so each occurs once. Thus the squared means summed over these eleven slots at a fixed residue are

    3|m|² + Σᵢ |m−mᵢ|² = 9|m|² + Σᵢ |mᵢ|² ≤ 9·106260/64 + 8·64.

Here |mᵢ|≤8 directly. Use B=28(9·106260/64+8·64) for the full mean. The zero native packet satisfies these bounds as well.

For Q the squared weighted norm without the removed means and d=.35, Gaussian linearization and the trace chord give

    log E exp(d Q/(2V)) ≤ log(1.001) − 154 log(1−d) + d B/(2V(1−d)).

This uses density only inside this one positive integral. The same bound holds for Q averaged over all packets by convexity. Consequently except on mass <2⁻¹⁸¹ over all 64 frequencies the average Q is ≤1200². Restore the removed means. Each of the eight highest planes falls in a different slot, since they are eleven planes apart and a slot has eight. In an affected lane there are sixteen consecutive letters, giving magnitude at most 8 by the triangle inequality. Thus their total weighted squared contribution per packet is ≤8·28·8² <120². The triangle inequality on the entire raw strip gives at most 1024·(1200+120)² after restoration. On all other slots take 66·256·28·106260 by the ordinary amplitude-four bound. The total fits 52100 million.

The remaining H argument is exactly the fixed-X₁ calculation of rawcaps.md. The mask law is fresh, its linear proxy .2625 in original/l3/shape.md yields the determinant chord with exponent ≤1.54, and the passing digit relation of earlytrace applies without any input tests. See anyhigh.py for rational comparisons.

For replication from original/universal use `python3 -B anyhigh.py`. It uses standard-library fractions only. The positive Taylor truncation lower and its geometric remainder upper bound ex are used only at nonnegative arguments, with ex at most one in its argument. The check lower(130/256)^256 > 1.001·64·2^181 includes both the union and the one-packet density. The final numerical H bins use hconst in earlytrace.py, the fixed-input determinant bound in rawcaps.md and the mask inequality of l3/shape.md. The checker does not require earlier setup restrictions from rawcaps. It is a written prior estimate.
