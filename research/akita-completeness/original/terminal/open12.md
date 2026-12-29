# Pricing all twelve original openings together

Use the weak or damaged lift of universal/lastpair.md with no test on F, and the actual stock law on reaching the L3 point. Let U be the physical energy in all twelve rows of O₃ after radix-32 decomposition and packing. Use nominal N=12·115248 and s=.9·step·10⁻⁶. After an absolute joint charge below 2⁻¹³⁶, at every retained pre-point state the following **unnormalized** point estimates hold on the indicated parts of the remaining event. The two parts together cover all retained points.

* The first part is regular points with U≤2260000 and all retained single Boolean faces with U≤2240000. For its integral of exp(s(U−N)) use these upper logs in nats.

| step | 100 | 82 | 70 | 80 | 66 | 74 | 72 | 68 | 64 | 60 |
|---|---|---|---|---|---|---|---|---|---|---|
| log | 1.348 | .978 | .775 | .943 | .712 | .841 | .808 | .743 | .681 | .622 |

* The second part is regular points with 2260000<U≤2570000. At step 60 the log is ≤−30.91.

The pre-point state can retain the whole actual tape, earlier choices and X₃, plus the independent prospective tuple. The cuts are made on the actual source before donor or binary replacement. Use a separate upper estimate on each part. In applying this to terminal/reflected.md first drop any further requirements on this endpoint after using their implications. The remaining factor beside the opening exponential must be independent of this endpoint. Then integrate the point, forget the pre-point tests and apply the two separate estimates to the other factors by their own allowed comparisons. The residual grade rules can differ between the two parts if they each cover every tuple in that part. The absolute cost is for bounded events on original paths, once and before first-success domination. These are opening bounds alone. They do not give the spectral tests or other conditions of reflected.md.

Run keep9.py, rank12.py, cos12.py and open12.py with terminal, l3 and universal on the Python module path, in addition to the preceding checks. The arithmetic uses rational inequalities with floating output only for diagnostics.

## A trigonometric envelope

For a centered word y use n=32ʲ, k the nearest integer to q/(32n) and a=16|k−q/(32n)|+16(n−1)/(31n). As in finish3.md the absolute digit is at most both 16 and

    32‖ky/q‖+a = 16(1−v)+a,   v=1−2‖ky/q‖.

Here the double bars denote distance to an integer. For each j=0…5 majorize its square by the cosine polynomial

    .021 + 10⁻⁶ Σ_{h=0}^{31} C[j,h] cos(πhv)

with the exact integer table in cos12.py. These coefficients were found by linear optimization, which is not needed for verification. Add four for the final digit. The mean of the resulting majorant is below 608. The centered function has absolute Fourier sum below 989, hence also absolute value below 989. Its variance is below 40271. Indeed the nonzero frequencies ±hk modulo q are all distinct in the indicated ranges, and cos(πhv)=(−1)^h cos(2πhky/q). Orthogonality gives exactly the sums checked in the script.

For clarity the majorant check covers the continuous interval. At every multiple of 1/512 in [0,1] and every integer crossing of 16(1−v)+a, the script compares the raw polynomial with the square of the capped floor, allowing a deficit .000999. At a crossing this takes the larger value. On intervening intervals the linear interpolation error is at most the maximum second derivative times (1/512)²/8, below .020 by the coefficient sum. The added .021 thus suffices even allowing .000001 evaluation error.

The evaluation uses Machin's formula with alternating arctangent bounds and rounds πv at scale D=10³⁰. The cosine series is evaluated through degree 46 by successive rounded terms. Its omitted absolute error is below 10⁻³¹. The initial angle error is below 1/D and each rounded term adds at most 1/D. The multiplier at term two is ≤10/12, and from term three on it is ≤1/3, so the sum of propagated term errors is below 100/D. The Chebyshev recurrence from this cosine uses one further rounding per step. The difference from the true cosine of a multiple is bounded by 1000·3ʰ/D by induction in the recurrence using |cos|≤1 and the checked bound on its initial approximation. With the sum of coefficient magnitudes below 500 after rescaling, this is below the stated evaluation allowance.

## The point integral

Use rank12.md. If row 9 is identically zero by the fixed structural test, fill it with independent uniform words as in that note. The augmented energy dominates U. All upper polynomials below are nonnegative globally. Handle the auxiliary words as follows. Include these independent dummy draws in the point integral and **use the augmented energy for all cuts and bounds**. The resulting weighted submeasure projects to the original one with the same excluded mass, and enlarges the exponential on each part. In this case the partition above is understood on this augmented space. No conditioning on auxiliary success is required.

For the degree-16 and degree-18 estimates start with Z, the total of the first six digit squares centered by 513 per unit weight, omitting top digits. Then U≤Z+517·2688. Use bias.md and tenherm.py at scale 12000, with their exact independent-grid moments at density (2³²/q)¹⁵³⁶. The total Wiener allowance for power i of Z is (12·224·16000)^i. The sum of absolute Fourier coefficients on frequencies confined to row 9 is ≤3634000^i. Indeed retaining just those coefficients is averaging over independent uniform prime words on all other rows. The centered sum there has absolute i-moment norm ≤50000 by the eighteenth moment on their independent extended grid. Expanding by powers and using the original allowance for one row proves the claim. For each monomial use the strong and weak error factors 2⁻¹⁸⁹ and 2⁻¹²⁴ of rank12.md respectively, and sum with absolute coefficients.

Through U=1740000 use degree 16 Hermite interpolation as in tenherm.py. The nodes are −3.5 through 3.5 at unit spacing, with the upper endpoint enlarged by 4·2688/12000 to allow for the missing top digits when converting the cutoff to an upper bound on Z. The independent moment is applied to the whole nonnegative majorant. On [1740000,1875000] use the squared product of degree nine with nodes −4 through 4 on the same scale. At true energy x in this interval its value is at least the value at (x−517·2688)/12000, since this is already above all roots.

For larger x use the 34th power of the sum of centered trigonometric majorants, whose pointwise value is at least (x−608·2688)³⁴. Its independent uniform prime moment is bounded by the same convolution as tenherm.moment with the verified variance and absolute bound, now on twelve rows. The total Fourier allowance is (2688·989)³⁴. For frequencies confined to row 9 use 280000³⁴ by the same expansion as above, bounding the absolute 34th moment norm on the eleven remaining rows by 58000.

On any one polynomial interval [a,b] above the Hermite cutoff, bound the integral by its numerator moment times the larger endpoint value of exp(s(x−N)) divided by the displayed polynomial lower bound. The logarithm of the ratio is convex, since each factor in the denominator is a positive power of a positive affine function there. This pays just one moment on the interval. The script uses this for each of the two regular parts. The direct charge above 2570000 uses the same smooth moment.

There are twelve single faces for the six restricted axes 3 through 8. On each drop rows 6,9,11 at cost 3·344960 and apply the degree-ten squared product tail of tenherm.py to the remaining nine rows with integrated character error 2⁻¹¹⁰ as in rank12.md. Use the whole unrestricted face in this calculation. This covers all intersections as well. Below the cutoff 2240000 use (12/Q)exp(s(2240000−N)) in the first part. The direct upper cutoff, twelve face tails and 2⁻¹⁴⁰ from the earlier incidences sum to less than 2⁻¹³⁶. The expression in open12.py uses the first part's cap on regular points and its smaller cap on these faces.
