# Projected double differences for the native response

Use the notation of [the band estimate](halfbands.md), [the stock source](../StockSource.lean), a fixed request and query, and fixed prospective masks. This removes a separate estimate of the double-difference probabilities for every input satisfying the following two conditions.

* The native words used in C are jointly uniform. A weaker sufficient condition is that the words touched by B are jointly uniform and independent of the remaining native readings in C.
* In the 4096 logical B sites let an arbitrary linear projection over the prime field have rank at least 4096−1968. The application must justify such a projection of the **recomposed** digits. The probability computed below bounds the original test if that test forces this projection of the raw integer response difference to vanish modulo q.

Take the first four and last four complete columns F, and in each use all sites i divisible by four, with all three planes. A consists of the remaining digits for the response row. For each selected row in resample, the bound is below 2⁻⁴⁹¹⁷. See [rankcarry.py](rankcarry.py) and [rankshared.py](rankshared.py). The geometry proving the projection rank is separate. No conclusion for arbitrary deficient native rank follows here.

## Sampling and the two squares

Let X be the list of all native words touched by B. Denote the remaining native readings by Y and write U in independent linear coordinates (X,Y,V) using a basis of the image of Y. For each word of X, let J record its source digits outside B, even if those digits are unused. For a completely used word J is empty. A is determined by (Y,J). Every word of X contributes a full block of eleven source digits or a prefix or suffix of them. This is because each selected interval of columns uses 32 consecutive 256-word chunks and the intervening gap exceeds eleven chunks. Digits at the other 192 positions of each group of 256 cannot affect B by the stride.

In the phase of [the band estimate](halfbands.md) one may include a passage indicator factored across A and B. In particular use passage on the response sites in the fixed row's columns, with every B site included. It must be a common measure for the Fourier comparison, with any excluded mass paid separately. First apply Cauchy–Schwarz redrawing X conditionally on (Y,V,J). In the resulting pair U,U+e the X values are independent draws given J. The A factor reduces to a function of (e,Y,J). Apply Cauchy–Schwarz again redrawing U given (e,Y,J), to obtain U,U+e,U′,U′+e. Remaining indicators depend only on the four B values. Under simultaneous translation of U and U′ by any d in D=ker X, the joint law stays fixed. Indeed each of the pair's common Y and two independent V coordinates has uniform law independent of its X coordinates, and the e increment has only X coordinates. Thus the fourth power is bounded by the chance, with the B indicators retained, that the adjoint of H_B restricted to D annihilates the alternating digit difference. Apply the hypothesized projection implication and drop the indicators. Recomposition is now legitimate because the four B sites passed, so each three-digit expansion was the raw integer response there. It would be insufficient simply to assume this for the unrestricted digit extension.

On each word separately, sample J from the true law, draw x,y independently given J, put e=y−x, and redraw x′ conditionally on (J,e), setting y′=x′+e. The native digit difference vector is d(y)−d(x)−d(y′)+d(x′). These vectors are independent across words. Each has nonnegative characteristic function on prime-field characters by conditioning on (J,e) and taking the squared modulus of the conditional first-difference transform.

## The 44 rows

An L1 signed mask of weight 31 acts invertibly on the whole 128-site lane over the prime field. Indeed q ≡ 5 mod 8 gives order 64 modulo 256 by successive squaring. The two degree-64 factors are X⁶⁴ ± √(−1), and odd support leaves at least one singleton after pairing coefficients 64 apart. With the stride of sixteen this preserves the selected sites. Each raw row therefore has the required rank after mask multiplication. By orthogonality the chance of zero is the average of a product of 44 nonnegative Fourier factors, one for each raw row. Hölder with equal exponents 44 bounds this by the geometric mean of the chances of zero projection on sums of 44 independent copies of each row.

For each native word with ℓ selected digits restrict its coordinates to the dimension ℓ−1 subspace of zero radix-eight recomposition modulo q. This holds identically, including for partial words whose other digits stayed fixed. Restriction costs at most one rank per word. In the resulting direct sum use row reduction of the projection with rightmost pivots, and expose words in order. Pivots in a given word impose a projection of its 44-copy sum of rank k equal to the number of those pivots, at a target determined by earlier words. Both arguments below give at most 2^(−3k) for any target. There are 64 selected words per group and rankshared.py counts 336 groups over the 44 rows for every r. The resulting exponent is at least

    3 (4096−1968−64·336/44) > 4917.

## Complete word

Here the four centered field words have uniform law on x+y−z−w=sq for some s in {−1,0,1}, with every admissible quadruple weighted q⁻³. Rename the positive and negative corners accordingly. Write δⱼ for this difference of balanced source digits. Let B=8⁷, so q=2048B−99. Put

    kⱼ=(Σᵢ<ⱼ 8ⁱδᵢ + 99s)/8ʲ             (1 ≤ j ≤ 7).

These are integers and |k₇|≤2. For each corner take its quotient X after seven balanced digits. Then the alternating sum of these quotients is 2048s−k₇. Let u,v,w be alternating sums after a further one, two, three balanced divisions respectively. Thus

    δ₀=8k₁−99s,   δⱼ=8kⱼ₊₁−kⱼ   (1 ≤ j ≤ 6),
    δ₇=2048s−k₇−8u,   δ₈=u−8v,   δ₉=v−8w,   δ₁₀=w.

This linear map on (s,k₁,…,k₇,u,v,w) covers the entire recomposition kernel over the prime field, already by setting s=0 and using the remaining triangular invertible minor on the last ten digits. Thus the k constraints still have k rightmost pivots in this order.

Use the following counting rule over 44 copies. For a single unnormalized integer histogram h let

    L(h) = (Σₓ (h^{*22}(x))²)^(1/44).

For 44 possibly different histograms with the sum fixed, their convolution coefficient is at most the product of L by Fourier inversion and Hölder. This applies to field constraints here because all individual coordinate ranges have width below 4096 and 44·4096<q. For an unconstrained sum simply use total masses. The rule iterates backwards over coordinates. Given all earlier coordinates in all copies, a pivot fixes the sum in that coordinate. After bounding the last coordinate, the new weights on each prefix are products of the previous marginal weights and the corresponding conditional L or total-mass bounds, by homogeneity. This proves the recursion in rankcarry.py, including when the histogram depends on the individual prefix.

To count from the low end at fixed s, generate the first seven digits of three corners freely. The fourth digit is forced at each step modulo eight. There are 512 choices per step. Conditional on the prefix, δⱼ has histogram equal to the coefficients of (1+…+X⁷)⁴ shifted by −14 and restricted to one residue modulo eight. This follows by counting four balanced digits with the required alternating sum. A pivot on the next k forces the sum of these δ's, so use the largest L over the eight residues. For a free coordinate use 512.

Given the low digits of a corner, its upper quotient ranges inside [−1024,1023] or [−1023,1024]. Indeed the low part lies in [−4(B−1)/7,3(B−1)/7] and the full representative lies in [−2³¹+50,2³¹−50]. The checker enlarges to the indicated full intervals, forms all pair counts indexed by the integer sum and three successive quotient sums, and joins the two pairs at difference 2048s−k₇. It tries every interval choice up to pair symmetry and every k₇, using sign symmetry for negative s. This yields histograms on (u,v,w). For each number of pivots take the largest bound from the backward recursion. The L operations round upward with 40 fractional bits. Finally apply the restriction on the sum of s if it is a pivot, using the maximum coefficient of the weighted three-letter polynomial to power 44. Otherwise sum freely. After dividing by q¹³² the integer checks give at least 3.11k bits. Only the proposed hundredths use floating point.

## Shared or partial word

Assume 2 ≤ ℓ ≤ 10, since ℓ=1 gives rank zero. Write M=8^(ℓ−1). For each J the ℓ digits retained are precisely the balanced digits of an integer x uniform on a consecutive interval of length n ≤ 8M. For a prefix, cut the centered field interval into balanced length-8M blocks and retain the actual endpoint lengths. For a suffix, hold the low digits fixed and take the quotient, giving lengths floor(q/8^(11−ℓ)) or its ceiling. In either case the field increment determines the ordinary integer difference e between these x values, dividing out the fixed radix factor for a suffix. Indeed 2(n−1)<q. Its law is (n−|e|)/n² for |e|<n. Given e, the base x is uniform on the intersection interval of length n−|e|. The first difference of the top digit is determined by e together with the lower differences, by ordinary recomposition. The lower ℓ−1 coordinates therefore parametrize the difference kernel, and the first-difference character there may be taken on just these lower digits, up to a constant phase at fixed e,J.

For a fixed character let f(r) be the squared absolute characteristic of the first difference of the lower digits under a uniform base modulo M with increment r modulo M. Thus 0≤f≤1 and f(0)=1. By convexity of squared modulus, partitioning the intersection into whole blocks of size M and a remainder bounds the actual squared characteristic by one minus the whole-block fraction times (1−f(r)). At each 1≤r<M, writing n=aM+b, the weight of these whole blocks relative to uniform r is

    M²/n² · Σ_{e≡r, |e|<n} floor((n−|e|)/M)
      = M²/n² · a (a−1 + 1[r≤b] + 1[M−r≤b]).

Average this weight over J with probabilities n/q per interval. The total shortfall below g=37/50, averaged over r and ignoring r=0, is ε<3·10⁻⁸ by the piecewise constant count in rankshared.py. Hence the nonnegative characteristic for this word is at most

    1−g+ε + g Eᵣ f(r).

Raise to power 44 and expand. Under the character average for any rank-k projection, the term (Eᵣ f(r))ⁱ contributes at most the zero-projection probability for i copies of the uniform cyclic model. Here the common increment r and two bases are independent uniforms modulo M. The same estimate applies to any target by nonnegativity.

Expose their balanced digits from low to high. At each of the ℓ−1 places, the difference of the two outgoing carries determines the next digit difference given the earlier carries, with coefficient −8. This is a triangular change of variables with invertible diagonal. Use rightmost pivots in the outgoing carry differences. Given earlier digits and the current increment digit, each outgoing carry is a constant plus a Bernoulli with parameter p equal to the translated increment digit modulo eight divided by eight. The two fresh base digits are independent, and each parameter separately runs uniformly over 0,1/8,…,7/8 as the increment digit varies. Thus by Cauchy–Schwarz the conditional absolute characteristic of the carry difference at frequency θ is at most

    1−4d sin²(πθ),    d=E p(1−p)=21/128.

At a pivot in i copies this bounds the maximum probability by the integral of its ith power, since the possible integer sums at fixed earlier digits have width at most 4i<q. The integral equals Σⱼ binom(i,j)(−d)ʲ binom(2j,j). Multiply over k pivots. The final binomial expansion with exact rational arithmetic gives at most 2^(−3k) for every k=1,…,9.
