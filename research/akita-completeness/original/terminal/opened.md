# Integrating the non-donor L2 opening term

This supplements fullray.md with an additional factor of conditional expectation at most one. It directly prices the first-order opening fluctuation, using only the actual unmodified L2 point. No extra hypothesis is imposed on X₂. Repeated or deficient short rows incur an explicit class-dependent adjustment. The excess expectation of fullray.md still has to be established.

Use the same notation t,β,M₀,γ there. In each of the 25 non-donor rows r of X₂ write xᵣⱼᵢ for its physical integer entries in column j and site i. Define the signature

    dᵣᵢ=(xᵣⱼᵢ−xᵣ₀ᵢ)_{1≤j<1024}.

Omit all sites with zero signature in what follows. Group the remaining sites, including across rows, by proportionality of their signatures over the rationals. Equivalently normalize them to primitive integer vectors with first nonzero entry positive. Since the physical differences have magnitude at most 32, every two-by-two minor has magnitude at most 2048. This is also proportionality modulo p.

Use the actual pre-decomposition O₂ field word yᵣᵢ of Stock.openingTrace and let f(y) be the sum of its eight balanced radix-16 digits plus four. Put

    κ=2t·1.05(4+1.05+4β+.53−2β·17/256),
    wᵢ=κ Re(conj(M₀) γᵢ),
    Y=Σᵣᵢ wᵢ f(yᵣᵢ),
    B=Σ_classes (Σ_{(r,i) in class}|wᵢ|)²,
    D=(1+Y+.6Y²)/(1.000005+.6(170.00001B+10⁻⁹)).

Then the conclusion of fullray.md continues to hold on replacing M by MD without changing the numerical cutoff table. In particular the remaining price in its deterministic alternative is P−3ℓ°−log D. If every nonzero signature lies in a separate class, the denominator is below 1.121. All constants are verified by opened.py. The score Y is the linear term when varying these opening cells at packed means in the first-frequency norm. Its payment relies only on the explicit definition, not on a remainder approximation.

## Proof

For any nonzero additive character of one retained word or two words of distinct classes the endpoint average has absolute value at most 9/p⁴. Indeed take any nontrivial prime-field linear combination of the selected coordinates as a linear functional on the vector of 32 K lanes per row, as in bias.md. Its evaluation after multiplying each input column by λ∈K is a trace functional of λ. Thus there is a K coefficient per column and the scalar output is the trace of their multilinear interpolation on the ten independent coordinates of the L2 point. At λ=1 its values are precisely the chosen linear combination of physical entries. By the signature condition these are not constant. So the K coefficients are not constant. The interpolation has a nonzero derivative on some axis, and its zero set in the other axes has probability ≤9/p⁴. Outside this set the character is killed by that fresh axis. This uses the common point across rows. The signature condition here suffices even if the full K-lane matrix has a kernel.

On the complete grid f is a sum of eight independent centered digits of variance 85/4. On the true field its mean in absolute value is at most 99·60/p and its second moment at most 170η. Indeed the digit vector is the injection used in the grid comparison, deleting 99 words, and |f|≤60. The sum of absolute normalized Fourier coefficients for f or f² is trivially bounded by 60p or 3600p. The character bound above therefore gives second moment ≤170.00001 on each retained site. For a pair of distinct classes the absolute product expectation is bounded by

    (99·60/p)²+(60p)²·9/p⁴.

Use Cauchy for a pair inside one class instead. The weight sum is at most 25 κ·57·170<3 by |M₀|<57 and Σ|γᵢ|≤√(128·224)<170. Hence E Y≤.000005 and E Y²≤170.00001B+10⁻⁹. In the singleton case B≤25κ²·57²·112 by the axis identity of quad2.md. Since 1+Y+.6Y² is positive, this proves E D≤1 at every fixed non-donor state before the independent L2 point.

In the payment proof first drop downstream indicators as in fullray.md, retaining the endpoint and weak-lift good comparisons up to their uses. D involves only the non-donor data and endpoint, hence it is held fixed while integrating the donor grid. After paying exp(Q−P), the sign tilt has conditional expectation one given the supports and non-donor data. The selected L2 comparison has already been used. Now drop the endpoint exclusions and average D at the fresh point. The retained pre-L2 state is independent of this point. The weak-lift comparison only uses earlier data and retains the L2 point table. No claim on the conditional distribution of a point after successful tests is necessary.
