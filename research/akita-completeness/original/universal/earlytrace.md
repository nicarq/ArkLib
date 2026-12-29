# An upper tail for the whole first half of X₂ on a repeated block

Use the unmodified fp32 experiment, any one nonzero native block repeated 1024 times and any ordinary query. Fix any returned root proposal, which is independent of setup. No conditions on a rank test, spectral norm, early opening, or query are imposed here. Write C for rows 0 through 15 of the actual X₂. Their packed physical energy E_C contains all of Z₁ and O₁, then 576 raw T₁ cells. With the prior exceptions below removed, for each positive integer k≤100,

    Pr[reach and E_C > e_k] ≤ 2 exp(−k).

Use e_k=10⁶ times bounds(g,k)[0] in earlytrace.py. These are increasing in k and e₁₀₀=230080000 holds deterministically after the exclusions. Use the rational values in the checker, which also prints ceilings in thousands. All exceptions are charged in schurtrace.md. In particular the high and low comparisons below are **marginal**, without requiring that the T₀ reading be uniform after fixing the whole X₁.

## Low and middle Z₁ planes

A logical word z on the L1 response has two low digits l,m, giving

    F(z)=l²+m²,   l=(z+8) mod 16−8,    m=(floor((z+8)/16)+8) mod 16−8.

This depends on z modulo 256. It agrees with the actual digits on passage and defines an extension on all prospective responses. Let S be the total physical squared norm of those two planes after packing. At slope s=i·10⁻⁸, i=5,10,…,160, low(s) bounds the natural log of the joint moment on arrival. Drop L1 selection at cost 1.000000002 by carry/argument.md.

At each of the 256 source columns take one block of 16 consecutive coordinates starting at 16u with 0≤u<128. Write w_j=1 for j≡0 mod 4, and 2 otherwise. These are the weights for logical energy by Stock.pack. By convexity it suffices to bound the expectation of

    ∏_{j=0}^{15} exp(32768 s w_j F(z_{16u+j}))

for each fixed column and u. Indeed S is 32768 times the average of the weighted sums of this form before exponentiation.

Expand on the group (ℤ/256)¹⁶. For each Fourier monomial, average the independent prospective L1 masks first, conditional on setup. By symmetry each row contributes a real characteristic of magnitude at most one. In this column exactly 44 rows of X₁ are repeated T₀ digits. These are 66 through 109 when the column is below 128, otherwise 65 through 108. By repeated.md there are eleven common degree-2048 digit slots dⱼ from the single uniform native product t, each appearing exactly four times, since 256 is coprime to eleven. The product of these 44 characteristics is nonnegative. Bound the modulus of all other factors by one. This removes every dependence on the quotient, suffix and heights of the fixed early input. It works even on columns whose last row includes a compression of the same t.

Now replace t by the full centered binary grid at density η²⁰⁴⁸, η=2³²/q, q=2³²−99. This is legal termwise because the retained product is nonnegative conditional on t. With Fourier coefficients replaced by their absolute values, the grid characteristic is exactly that of the sum of the eleven digit slots acted on by eleven independent sums bⱼ of four prospective masks each, expanded to stride 16. The following bound integrates the grid at a fixed such tuple, without assuming that the characteristics conditional on b are nonnegative.

## Scalar decay from the eight lowest digits

For a fixed output 16u+j the coefficient of tap p of bᵢ multiplies the position 16((u−p) mod 128)+j of dᵢ, up to sign. In t this is a letter of plane

    d=(8i+floor(((u−p) mod 128)/16)) mod 11.

Call (i,p) eligible when d<8. There are exactly 1024 eligible pairs, since at fixed p the eleven choices permute the planes. Across the sixteen outputs all underlying t words are disjoint by their residues modulo 16, so the conditional characteristic factors. At one output the 1408 digit letters are distinct as positions in the whole expansion of t, although multiple letters may use the same original word.

Write Z=Σ bᵢ[p]² and Y=Σ 1{|bᵢ[p]|=1} on the eligible pairs. The tuple has Z≥300 and Y≥125 except on auxiliary mask mass below 2⁻¹⁹⁵. Indeed for either penalty p(x)=x² or p(x)=1{|x|=1} use positive z,a and put

    g=Σ_x exp(−a p(x)) [Xˣ](1+zX+z/X)⁴.

For threshold n the probability below n is at most

    exp(an) g^1024 (1+2z)^(4·384) / (2^129 z^31)^44.

Expand into nonnegative weights, extending each colex list to the full support shell and then to arbitrary support counts with the indicated fugacity. A valid actual signed mask has probability 2⁻¹²⁹ and weight z³¹. Use (z,a,n)=(.21,1.14,300),(.17,1.80,125) and sum the bounds. This auxiliary probability is paid inside the moment, never discarded as a history event.

A grid word has ten independent uniform low letters in [−4,3]. The top has four uniform lifts translated by the sign of the lower block as in terminal/center.md. Unless low letters 8 and 9 both vanish, the sign depends only on these two. Thus with probability 63/64 all eight lowest letters remain independent uniforms upon fixing the higher letters and the top. On the other event take characteristic modulus one. At harmonic h the uniform eight-letter characteristic at argument x has modulus at most

    exp(−.00157 min(120,dist(x,256ℤ)²)),

checked by earlier.abs_hat for all residues. For the original word sum these capped costs D at x=h bᵢ[p] over its eligible positions. There are at most eight. The modulus after averaging this entire word is at most

    (1+63 exp(−.00157 D))/64 ≤ exp(−.00149 D).

Take the chord of the convex log on 0≤D≤960. The endpoint check uses rational exponential upper bounds. Independence over original words now gives the scalar price exp(−.00149 N_h), where 1≤h≤128 is the distance to zero and

    N_h ≥ 125 min(120,h²),
    N_h ≥ 300 min(7.5,h²)   if h≤32.

The second line uses |bᵢ[p]|≤4, so there is no alias and 120≥7.5 bᵢ[p]². The first uses the unit entries at every harmonic.

In earlytrace.py, cell(x) upper bounds the sum over the 256 frequencies of the absolute Fourier coefficients of exp(x F) times these scalar prices. For every value of F replace the exponential by an upper rational approximation and add the mean of upper minus lower to each nonconstant coefficient modulus. Use both signs of every harmonic, harmlessly counting the self-conjugate frequency twice. On the bad auxiliary mask event the Fourier ℓ₁ mass is at most 16 times the maximum value per factor by Parseval and Cauchy. Consequently with x=32768s the overall price before taking logs is at most

    1.000000002 η²⁰⁴⁸ (cell(x)⁴ cell(2x)¹² + 2⁻¹⁹⁵ 16¹⁶ exp(117440512s)).

This argument needs the shared tuple b throughout the sixteen positions. No product law across columns or successive u has been used.

## Opening and high-plane costs

At the independent L1 opening point the 110 openings come from Stock.openingEarly. For each fixed row and each logical lane of 128, recombine the four coordinates as a single extension value. It is a multilinear polynomial in twelve extension axes, with Boolean evaluations among [−4,3]. If constant its total energy over the four words and eight digits each is at most 16. Otherwise select a variable with nonzero polynomial derivative. Except on probability ≤11/q⁴ at the other axes, the extension is uniform when varying that variable, giving four independent field words. Jensen over the 110·128 lanes with weights proportional to the packing weights multiplies the slope by 110·224=24640. The four words have the same weight since their indices differ by 128. Therefore for each fixed X₁ the log price at slope s is at most opening(s), using η⁴ for the four-word grid and 3520·14336 on the derivative exception. The constant alternative is no larger, by Jensen or the arithmetic check. This uniform bound adds to low(s) because the opening point is independent of the L1 response and its selection. Later tests are dropped before this integration.

For the high plane use a separate marginal tail. The logical weighted energy of X₁ using w on its 2048-word cells is at most 1,250,000,000 except on prior probability <2⁻¹⁶⁰. In the repeated T₀ part take weighted cost at most 245000 on one native product, then multiply by 1024 for its repeated occurrences. This one-product tail follows by Chernoff at .008 on its ten grid low digits and the deterministic bound 4 on each top square. Charge 16 per scalar square of every other slot of X₁. This proves initial().

Let A act on the 110 L1 masks by the raw response weighted by √w. Expansion has stride 16 preserving these weights. Thus tr(AᵀA)≤128·1250000000. Its largest eigenvalue is at most half the trace, since the Gram commutes with simultaneous signed cyclic shift and has no one-dimensional invariant eigenspace (the shift raised to 128 is −I). By the fresh-mask proxy .2625 in l3/shape.md, the Gaussian determinant estimate and its chord, the raw weighted square at tilt u/(.525·64·1250000000) has log moment at most −log(1−u). Add .001 for stopped dominance. For any positive b write

    c_b=max(0, max_{j=1,…,8} [b j²−(256j−136)²]).

On passage the high digit h satisfies b h²≤z²+c_b. The sum of logical weights is 917504. Therefore at joint cost exp(−k) the high energy may use the minimum of the bounds in hit(k), including its deterministic ceiling 58.73 million.

For the 576 further raw cells of C use 5·687165≤3440000 by marginal.md. Applying Chernoff to the joint low, middle and opening price on the displayed grid of slopes, or the deterministic ceiling 167.91 million, gives the first tail of cost exp(−k). Add the high tail and the raw allowance to get the claimed e_k. Taking minima over deterministic choices incurs no union over slopes.
