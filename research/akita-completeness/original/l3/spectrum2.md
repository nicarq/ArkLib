# L3 Fourier price with two fresh image planes

Fix the same original stock L3 history as in l3/review.md. For each column being priced, use any two images admitting the independent uniform field upper comparison of spectrum3.md. Except on joint mass below **1.001·2⁻¹⁵¹**, the rejection bound uses the increasing price in two.txt at that column energy, rounded upwards to a multiple of 50. This price can be mixed with the unconditional price or the three-plane price on other columns by including the respective exceptional bounds. Only the indicated two planes in the current column require a comparison. In particular the other images, response, opening and binary suffix can be correlated with them. Choices must be on the earlier variables before the relevant comparisons. An individual scalar rank deficiency d among the two images can alternatively be allowed at cost 16ᵈ as in spectrum3.md.

Use spectrum2.py, twotable.py and two.txt with spectrum3.py and the l3 scripts. At 51500 the price is .507915934, at 55000 it is .955375370, and the last cap of price ≤.975 is 55100. The unconditional table allows 53750. These are written proofs with arithmetic checks.

## Auxiliary kernel

Keep M=1024, the 67 rational tilts q, rotated transform F, colex prefix and two thresholds t=496,529 of l3/spectrum.md. All randomness introduced here is confined to the bound. For either scalar upper tail of S dominate its indicator pointwise by the average of the indicators of S+H≥t, where H is a sum of two independent bits with probability q/(1+q) of one. Apply the same tilted periodic majorant without padding to this sum. With θ=2πj/M the absolute value of the new Fourier multiplier from H is exactly

    |E[q^(−H) exp(iθH)]| = |(1+exp(iθ))/(1+q)|² = A(q) cos²(θ/2),
    A(q)=4/(1+q)².

On the low frequencies |j|<40 simply multiply the previous unpadded bound by A(q). Use the smaller frequency-specific multiplier on the high frequencies.

Put c=(31/126)((q¹⁶+q⁻¹⁶)/2−1)/256. If V₁,V₂ are the two physical cell energies and E bounds the total, the remaining ten transforms on every rotation are bounded by K exp(c(E−V₁−V₂)), where K is the same twelve-row factor as in l3/spectrum.md. Indeed use its cylinder estimate with just these ten rows and two zero rows: the weight at every position is at most 31/126. For the two selected cells at high frequencies use the factors

    G=|F| exp(−c V).

Thus the required high-frequency statistic R(q) is the average over rotations and M frequencies of

    w(q,j) G₁ G₂,    w(q,j)=cos²(θ/2)/(5 |1−q exp(iθ)|),

with signed frequencies of absolute value below 40 set to zero. In particular 0≤w≤1. We show R(q)≤9/65536 outside the stated exceptional event simultaneously for all tilts. The resulting high-frequency price at threshold t is bounded by

    A(q) 65536 qᵗ · 5 · (9/65536) · K exp(c E).

This is the correction in twotable.py, which adds it to every amplitude of the low-frequency estimate. For fixed tilt the proof of convex interpolation in l3/review.md still applies by positive scaling and addition of an exponential. Take the earlier unconditional price when smaller.

## Exact support moments

For the second moment we can ignore the damping factor. Compute the bound C₂(q,j) on E|F|² as in spectrum3.md. Place a frequency in the first set if C₂≤2⁻¹⁰⁰, and use the fourth moment otherwise. All choices are deterministic functions of q,j. By the two independent planes and the triangle inequality in L², the first set contributes a nonnegative variable of norm at most 2⁻¹⁰⁰. Its chance to exceed 2⁻¹⁶ is at most 2⁻¹⁶⁸.

For the second set use the scalar transform z(a) of spectrum.md at physical magnitude a. Use the checker’s exact rational D(a) with

    exp(−4 c a²) ≤ D(a) ≤ 1.

The upper rounding exp_up follows from exp(x)≤(1−x/2²⁴)^(−2²⁴) and integer arithmetic, also for negative arguments. To justify using the rounded D even with cancellation, first multiply |F|⁴ at fixed cell by the product of D over every physical entry. This dominates G⁴ pointwise. Expand this larger quantity before taking expectations. Do not replace individual complex summands by larger real factors within a cancellation estimate.

There are four supports, two plain and two conjugated. At one position use x plain and y conjugated memberships. Its factor is

    f_xy(a)=D(a) z(a)^x conjugate(z(a))^y,   m_xy=binom(2,x)binom(2,y).

Use 0≤x,y≤2. For independent grid letters u,v uniform from −8 through 7, form

    S(Z) = Σ_xy m_xy |E f_xy(|u|)| Z^(x+y),
    B(Z) = Σ_xy,hk m_xy m_hk |E[f_xy(|u+v|) f_hk(|u−v|)]| Z^(x+y+h+k).

As in spectrum.md each rotation still has 32 singleton and 48 independent pair groups. Negacyclic signs disappear in z. Summing absolute values of the group expectations and extending the four support choices to all patterns with **combined** size 124 gives

    E G⁴ ≤ C₄(q,j) = [Z¹²⁴] S(Z)³² B(Z)⁴⁸ / 2³⁹².

No probability distribution on this larger pattern set replaces the original law. In particular the denominator is the fourth power of the actual 2⁹⁸. The integer recurrence in spectrum3.md with the two polynomial degrees doubled computes this coefficient exactly after outward rounding.

The code uses GRID=10⁹ throughout. D is exact on this grid. The real and imaginary parts of z have individual error at most 1/GRID by spectrum.py. Both true and rounded complex magnitudes are at most 1.27 there. With at most eight factors and the D entries of modulus ≤1, the magnitude error in each averaged term is at most 8·2·1.27⁷/GRID < 128/GRID. The code adds the latter per term before multiplying by its multiplicity. The integer square root in the magnitude calculation rounds upwards.

## Summing the prices

The two independent grid planes give L⁴ norm at most √C₄ for G₁G₂. For the second set define

    J(q) = (1/M) Σ_{j in second set, 40≤j≤512} (1+1{j<512}) w(q,j) √C₄(q,j).

By the triangle inequality, including the rotation average, this is an upper bound for the L⁴ norm of its contribution to R(q). Using the upper cosine interval endpoint simultaneously enlarges the numerator of w and decreases its denominator. The checker rounds the weighted square root upwards at 180 bits. Markov and the union over all 512 columns and tilts cost at most

    512 · (67·2⁻¹⁶⁸ + 2⁵² Σ_q J(q)⁴) < 2⁻¹⁵¹

before the grid density. The second threshold is 2⁻¹³, and 2⁻¹³+2⁻¹⁶=9/65536, as asserted. There is no independence assumption among frequencies, rotations or columns.
