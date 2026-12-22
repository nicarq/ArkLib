# Event prices for the total low energy

Write Z=Σ_j L_j=Σ_p L(p), C=14336, M=1024 C. Use the reached subprobability µ through L1 and a raw prospective L2 draw. For an arbitrary weight 0≤W≤1 put p=∫W dµ. Earlier stops contribute zero. Then

    ∫ WZ ≤ min{7546758, T p+H, (T−768C)p+H+7546758−256·4817},
    ∫ (Z−T)_+ ≤ H.

These hold simultaneously for all the lines in [aggregate.log](aggregate.log). Each row gives a reference mass used to choose the line, T1 threshold and degree, T0 threshold and degree, T, H rounded up to fourteen decimal places and an integer tail threshold. [The calculation](aggregate.py) uses the exact H internally. The reference mass does not restrict the line. By Jensen the same statement holds for the L2 prefix mean and arbitrary weights on prefixes. A raw law through L1 may also use these upper bounds.

For example T=13324544 has H<.172010321. Thus the mass with Z≥13496555 is at most 10^−6. Other choices give 10^−8 at 13813011 and 10^−12 at 14039987. For any nonnegative intercept h the line t p+h at the event W=1[Z≥u] gives mass at most h/(u−t) when u>t. The three offered lines are applied separately.

## Marked sides on the original law

On a nonzero request use the first occupied root digit column and one active root row as in assembly.md. Except at raw mass 2^−128 by pooledcost/activation.md there is an r<60 containing a nonzero response digit. At a fixed passing L0 draw this gives a T1 image from a nonzero fixed multiplier. It is marginally uniform with no projection loss. The corresponding eight T1 groups intersect the eleven T0 groups in at most three, since the T0 groups advance by three modulo 32 and modulo 64. Hence choose 128 T1 and 128 disjoint T0 sides, even with different low-pair indices. The choices are fixed before integrating setup. For a zero request Z=0.

For a marked side put X=L−4816, which is integer valued and at most 9520. Use the moment estimates of lowcost/low_charge.md, From labels to moments, and pooledcost/slots.md. At each fixed passing L0 draw, before the L1 selection factor, they bound the moments through order 16 by the independent uniform low-digit comparison plus the stated absolute errors. These apply to the raw extension on which the chosen channel is defined, including through L1 coefficient failures. The comparison uses only that channel before using any other observation. Equivalently the nonnegative integral of a squared polynomial on the reached raw submeasure is bounded by its reference integral plus the errors times the absolute coefficients. Use source index −1 for T1 and 4 for T0. Both marked options integrate all masks, the original common point and the original setup. No product bound across these marks is required.

Take the rounded orthogonal polynomial p_d of degree d=1,...,8 from lowcost/tailsingle.py. Write q_d=p_d². For a source h define

    A(d,h) = E_ref q_d + Σ_i |coefficient_i(q_d)| error(i,h).

This is numerator(d,h) in that script. For integer 0≤s≤9520,

    H_h(s) = min_d A(d,h) · max_{s<i≤9520} (i−s)/q_d(i)

bounds the raw integral of (X−s)_+. Discard a degree with a zero denominator in this range. Take the empty maximum as zero. aggregate.py checks every integer in each chosen interval by cross multiplication. For the corresponding tail X≥s replace the last maximum by 1/min_{s≤i≤9520} q_d(i). This is the marked tail in peak.py and maximum.md. For the extra T1[109] option used only in maximum.md the same result holds after adding the local comparison loss of pooledcost/lastrow/README.md.

## The affine offers

With s₁,s₀ for T1 and T0 take

    T = 768C+128(9632+s₁+s₀),
    H = 128(H_{−1}(s₁)+H_4(s₀))/p1 + (M−T) 2^−128/p0.

The positive part of the sum above T is bounded pointwise by the sum of the 256 marked hinges. On cancellation use the full cap M. Apply the same true L0 coefficient normalization and subsequent L1 factor as in assembly.md, allowing total normalized cancellation mass at most 2^−128/p0 before the L1 proposal. Charging cancellation by M−T already at the earlier level needs no later factor. Multiplying by W and using W≤1 on the positive part gives the first affine offer.

For the other offer keep the remaining 768 sides at their ordinary integrated estimates. In the enumeration of assembly.md every removed side had credit at most 9519. Even on a layout where the chosen T1 and T0 markings are not the ones used in the enumeration, deleting them loses at most 256·9519 if whole groups are removed. Choose all eight T1 groups and eight complete disjoint T0 groups. On a cancellation choose any sixteen groups. Where a chosen group had only an averaged estimate, deleting the whole group preserves the other estimates. Therefore the remaining gain on the good part is at least 7133696−256·9519. Use the original two exceptional costs without decreasing them. The same calculation gives an integral at most 7546758−256·4817 on these sides, since C−9519=4817 and the L1 factor is at least one. The 256 marked sides alone cost at most (T−768C)p+H on the event, retaining the cancellation accounting. This proves the second offer.
