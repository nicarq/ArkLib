# Why the remaining chunk condition cannot simply be dropped

The [dependent-opening result](dshift.md) still uses [nearjoint](nearjoint.md) test 2. Even with T onto on [640,2560) and **all root openings zero**, that condition cannot simply be dropped from the [45-product comparison](complete.md) used on this path. On one fixed input the full comparison with its stated retained readings has total variation error **above .99999**. Even [suffix](suffix.md) at the single column j=224 with its listed retained readings would have error **above .93749**. These bounds are only on the proposed comparisons. They imply no lower bound on honest exhaustion or on the error of the two image conclusions themselves. The distinction matters because one can still change which readings are retained.

Use [the original ideal experiment](../Challenge.lean), q=2³²−99, n=2048, with polynomials represented in degrees below n unless a formal product is specified. Run [lowcarry.py](lowcarry.py).

## A fixed input

Write Uᵢ for big setup slot i. In each native row b<256 set the only nonzero entries to Xᵃ in column b and X^(a+1) in column 640+b, where a=b mod 30. In each row 256≤b<1024 put X only in column 640+b. These are [legal entries](../StockSource.lean). For a monomial Xˢ in column i use the single native coefficient 128^(i mod 5) at address 2048(512b+floor(i/5))+s. The addresses are distinct. Choose the ordinary Boolean point with h=31 selected in openingEarly. All exponents are below 31, so the openings and D vanish. Every native row has its own exterior unit, hence T is onto on [640,2560). Each column has just one contributing row. The root response uses only shifts by 0 through 30 of masks supported on multiples of 32 through 2016. It has no wrap and magnitude at most two everywhere. Thus the first root attempt always passes.

Write m_b for the expanded root masks. Except on mass below 10⁻⁸, the 256 polynomials Xᵃ m_b for b<256 are linearly independent over the prime field. The 30 classes a have disjoint coefficient supports, each with at most nine masks. At fixed supports and magnitudes each mask has 41 independent signs by [rootMask](../StockSampler.lean). Given i earlier masks, an i-dimensional span has an injective projection onto i coordinates and hence contains at most 2ⁱ choices of the next sign vector. Sum 2^(i−41) within and across classes.

## The projected direction kernel

On this good root event T and the actual first upper quotient determine the 256 setup constants Uᵢ(0) for i<256. To prove it, consider a difference u preserving these readings. Since the masks and T are held, the upper quotient fixes the upper part of the setup product with the root response. The exterior-only rows force u_{640+b}=0 for b≥256. In each other row the reduced equation forces

    u_b + X u_{640+b} = (1+Xⁿ) u_b(0)

as a polynomial, since the left side has degree at most n. Consequently the entire formal product of the setup difference with the root response equals

    (1+Xⁿ) Σ_{b<256} Xᵃ m_b u_b(0).

Every summand after the common factor has degree at most n−2. The zero upper part therefore gives u_b(0)=0 for all b<256 by independence.

In particular test 2 fails on this event. A kernel on the first 256 slots specified by complete formal sums on width-256 chunks of total rank ≤2558 would have rank at least ceil(256−2558/256)=247 on the constant coordinates, by the [whole-slot bound](complete.md) with G=X and no reduced equations. The actual projection has rank zero. Nor can extra changes on [256,640) help.

## Observable identity for the next quotient

Take the first L1 proposal with expanded masks pₜ and let z be its response. On passage, let A₁(0) denote coefficient zero of the field-valued L1 quotient in [aQuotient](../StockFold.lean). The difference of formal products defining that quotient is

    Σ_{t<110} pₜ T₁[t] − Σ_{i<256} zᵢ Uᵢ.

Its reduction is zero by the definitions of images and response. Therefore its coefficients n and zero agree. In particular

    A₁(0) = Σ_{t<110} pₜ(0) T₁[t](0) − Σ_{i<256} zᵢ(0) Uᵢ(0).

On the right, apart from the 45 late T₁ readings every term is determined by the retained data of suffix. Use the unique constants above on attainable data. For j=224 the retained suffix includes cell 58·512+224=29920, the first A₁ cell. Its first packed entry is unchanged by pack and is the low radix-16 digit of the representative of A₁(0). With the full remaining S₂ one recovers A₁(0) itself from the eight digits, since the representatives form q consecutive integers in the representable interval.

Use as a bounded test the good root event, passage of the first L1 draw, a nonzero pₜ(0) at some late index, and agreement with the displayed identity, using just its low digit for suffix. At each fixed retained record with the tap condition, the right side under independent uniform late readings is uniform on the field. Its probability of agreement is at most 1/q for the full test and ceil(q/16)/q for the single-digit test.

Under the actual law at fixed X₁ the first L1 overflow probability is below 2·10⁻⁹ by the [signed sum bound](../../carry/argument.md#first-passing-draws-at-l0-l1-and-l2). The checker uses the first hundred positive-series terms in each exponential denominator. The tap probability at a single late index is the fraction of the first 2⁹⁸ colex supports containing zero. The count in a prefix of length r takes the largest j with binom(j,k)≤r, counts binom(j−1,k−1) hits from the complete block, then recurses with k−1 and the remaining length. It exceeds 31/128 here. All 45 draws are independent before testing passage. Subtracting the no-tap probability, overflow bound and root exception from one leaves mass above .999996. This proves both separations with the original first-passing rule.

Thus paying arbitrary scalar codimension 2558 in place of a chunk correction can destroy the very low-degree directions used in the donor argument. A route aiming for T surjectivity alone has to avoid this full joint replacement or change the retained observations. In particular this example uses the first quotient as a retained observation and does not address a comparison that drops it.
