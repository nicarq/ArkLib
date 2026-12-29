# Integrating the three phase terms of the L4 proxy

Use the original Full comparison, admission, opening and setup premises of covtab.md including the weak root lift. Add the coverage hypothesis below on early homogeneous T₁ readings, charged separately if imposed only on part of the root history. This written result eliminates C=3b₃ from that residual test. Run phasegrid.py after lowgrid.py, covtab.py and their dependencies.

## Coverage and remaining moment

Choose any subset of X₂ rows 16 through 23. In those rows all source cells are T₁ digits from product indices 4 through 68. Of the products touched with indices below 65, require each either identically zero or jointly uniform together with all the other designated nonzero products. This is a condition on the linear map from the uniform setup prefix, given the input and returned root mask. No independence from the rest of X₂ is imposed. Indices 65 through 68 already admit the comparison of ../universal/complete.md. Count, for each k in [0,1024), how many chosen rows have a nonzero-law product at column k. Let m be the minimum over k. Put n=m+3 on the weak lift and n=m+4 on the strong lift of lowgrid.md. The proof needs only the stated lower bound on n.

Use A and B of covtab.md with the actual spectrum of cash4.md. Explicitly,

    A = S + 3(μ−χ−23.2) − log D,      B=3(ℓ°−ℓ₀),
    M = D exp(3χ−B−K),                R=(W−1−exp(6.5) M)₊.

The new M satisfies E[1_good M]≤1.01². The following table uses the same 705000 reference or earlier-opening alternative. Its third column suffices when S=0. Otherwise use the excess test in the fourth column.

    n       K       A+B at most      E[1_eligible R] at most
    10    5.861         .639                  268
    11    5.397        1.103                  268
    12    5.077        1.423                  268

As in covtab.md on μ>23.2 the unclipped W equals M exp(K+A+B). On μ≤23.2 it equals exp(S). Thus another sufficient pair of tests is E[1_eligible exp(S)]≤268 and E[1_eligible M exp(A+B)]≤1.01² exp(6.5−K). The resulting joint charge is below exp(−92) including the common exp(−94), the overlap and occupancy exclusion <2⁻¹⁴⁵ and the new exclusion <2⁻¹⁶⁷, apart from the earlier setup and comparison exceptions. There is no further covariance or phase cost to add to K. The full quadratic fluctuations of the actual response and opening, movement of the maximizing eigenvector and S are all retained inside A. In particular the μ appearing here is not replaced by a Rayleigh proxy. These remaining moment estimates are unproved.

On the particular family of ../rank/variant.md use the strong first lift and its fixed-row rank event on 4 through 59. The products 60 through 64 are zero. With all eight rows chosen the minimum coverage is 7: the holes in rows 22 and 23 occur in disjoint columns. Hence n=11. Use the earlier rank exclusions of that family externally. This example does not imply any coverage statement for general inputs.

## Comparison order

Work on the good reached law. Integrate D at the fresh L2 point, use the prospective L2 comparison, then replace the late T₁ grid as in covtab.md, with the same two 1.01 factors external. Conditional on all L2 masks and non-donor cells integrate the five donors by fivepredict.md. Before the subtraction K, the remaining integrand is

    exp(.003+L+3ℓ₀+3b₃).

Here L and the coefficients multiplying the phase characters in b₃ use only the five donor masks. Keep their occupancy and overlap tests. The phases themselves use the other X₂ rows and masks. The binary grid integrates to one. All other L2-dependent conditions may be dropped on this nonnegative term.

Freeze the donor masks. In b₃ the k-dependent part of a harmonic is the character of the physical sum of non-donor signed rotations at site i. The offset, including the donor means, is constant across k. At each site i and for h=1,2,3 the absolute coefficient of the cosine, in the average over all 1024 columns, is at most

    6·1024 |gᵢ| uₕ G^(h²(310−nᵢ))

with u=(2.388,1.224,.827), G=.993612 and nᵢ the singleton count of covtab.md. Use the chord between 0 and 130 for nᵢ, together with Σ |gᵢ| nᵢ≤155·.003562 and Σ |gᵢ|≤.014163 from linear4.md. The sum of these bounds is less than 40. By convexity it suffices to bound the exponential of 40 times one cosine average, with any fixed phase, at any one i,h. Further split k by floor(k/16) modulo 3. Each class has at least 336 positions. Use Jensen over uniform subsets of exactly 336 positions in each class.

## Sign averaging before the earlier comparison

Let N=336 and u=40/N. Expand the product over the chosen positions of exp(u cos θₖ) in its absolutely convergent exponential series. A term with multiplicity j at k has weight u^j/j! and is an average over j independent choices of the sign of θₖ in the character. Let dₖ be the resulting signed sum of these j ones. Ignore constant phases by absolute value after integrating the non-donor signs.

At a chosen sign site s, write v=3λᵣ mₛ using the deterministic one-row vector of proxy.md. The signed character average including the linear tilt has modulus

    |cosh(v+i x)| ≤ cosh(v) (1−b+b cos(2x)),     b=.247,

where x is the appropriate sum of the physical entries at this site with frequencies hdₖ modulo 256. Indeed the ratio squared is 1−sin²(x)/cosh²(v). Use the tangent to the square root and 4bH²≤1, with H=1/(1−max v²/2)≥cosh(v). Drop the parenthesis on every row except the chosen T₁ rows and the following Z₁ rows. For each k class there are four r in [0,12) with (64r+floor(k/16)) divisible by 3. Exactly the same four work throughout that class. In each of them every selected cell is a low plane. On the weak lift also omit row 6 if present.

Now the retained product is nonnegative. The only required earlier data are the indicated T₁ and Z₁ digits. Apply the stopped L1, root B₀ and T₀ grid comparisons of lowgrid.md, discarding unused observations. The conditional low grid retains the early setup prefix, so one may subsequently integrate the chosen early nonzero T₁ products by the coverage hypothesis. Their field-to-grid price is at most η^(65·2048)<1.004. The late comparison grid is independent of these readings. The total extra density beyond the two external 1.01 factors is at most

    1.01·1.05·1.000000005·1.004.

This order matters. A nonnegative estimate was taken after sign averaging before using the marginal low grid. There is no conditioning on the other X₂ rows when using that grid.

## Independent digit calculation

In a retained row define eₖ=1 for j=1,3, eₖ=4 for j=2 with equal signs, and zero otherwise. Put Tᵣ=Σ eₖ over positions using a uniform grid in this row, and T=Σ eₖ over all N. Then Tᵣ≤T and Σᵣ Tᵣ≥nT. For the uniform logical digit characteristic ψ at frequency divided by 256, the checker uses

    |ψ(2hdₖ l)| ≤ a^(l² eₖ),    l=1,2,      a=.9747.

Expand each parenthesis from the sign bound by selecting its cosine with probability b, then selecting either orientation equally. One selected singleton site gives at most a^Tᵣ. One selected physical site in a non-singleton pair gives a^(2Tᵣ), and both sites together give a^(4Tᵣ), since the two character coefficients on the logical pair are then 0 and ±2 in some order. The physical signed shifts only permute and negate the entries. Thus at fixed support the product price apart from coshes is z per selected singleton and y per other selected site, where

    z=1−b+b a^Tᵣ,      y=1−b+b a^(2Tᵣ).

For ignored rows take y=z=1. Use y³¹ and expand the remaining factors cosh(v) times z/y on singleton sites, cosh(v) elsewhere. All are at least one. The prefix inclusion bound gives an upper price

    exp(.246 Σₛ (cosh(v)−1)) y³¹ (1+.246 H(z/y−1))³².

The product of the exponential factors over 25 rows is at most exp(1.424) by cosh(v)−1≤Hv²/2 and the squared coefficient computation in phasegrid.py. The remaining expression is at most

    F(Tᵣ) = ((1−a₀)y + a₀ z)³¹,     a₀=.257.

Indeed (1+.246 H x)^(32/31)≤1+a₀ x by its chord between zero and b/(1−b), and x=z/y−1 is in this interval. The function F is a polynomial with nonnegative coefficients in a^Tᵣ. Its logarithm is convex in Tᵣ and F(0)=1, so the product over rows is at most F(T)^n, including when T=0.

Finally write F(T)^n=Σⱼ pⱼ a^(jT), a probability polynomial of degree 62n. Summing the multiplicities and orientations at each k separately gives the bound

    Σⱼ pⱼ [1+u v+u²(1+v⁴)/4+u³v/6+exp(u)−1−u−u²/2−u³/6]^N,   v=a^j.

Its log is at most 2.729, 2.265 or 1.945 for n=10,11,12. All upward roundings in the polynomial computation use denominator 10³⁶. Add the earlier log density and 1.424+.003. The remaining five-mask expense is bounded by 1.641 from the q=1 row of covtab.md. This gives the table.
