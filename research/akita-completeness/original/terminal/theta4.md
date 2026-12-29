# A sharper four-site mask price for one direction

Use the same comparison, exclusions and moments as dirprice.md. The following grade costs at most 5 exp(−x) on the prospective eleven masks, or 5.05 exp(−x) on reached selected masks beyond the common exclusions. One extra test per grade replaces the four-site contribution only. The K and v columns of dirprice.md are unchanged.

| x | f in millions |
|---:|---:|
| 3 | 34 |
| 7 | 36 |
| 14 | 41 |
| 24 | 55 |
| 36 | 83 |
| 50 | 138 |
| 64 | 244 |
| 76 | 423 |
| 86 | 665 |
| 94 | 920 |
| 100 | 1201 |

Run PYTHONPATH=../l3 python3 -B theta4.py with thetaenum.py alongside. The optional thetaclip.py prints the same columns as dirclip.py with these f values.

## The extra test

For four distinct physical sites with signs encode the signed positions by z₁,…,z₄ mod 256. Adding 128 reverses a sign. Put H for the real map taking each length-128 mask to its signed sum of translates in the four-site cost, before packing. Up to an orthogonal reversal of the input this is negacyclic convolution by the sum of the four monomials X^zⱼ. In fact at physical coordinate k the sum is ∑ c(zⱼ−k) with c extended antiperiodically. Thus B=HHᵀ has constant diagonal 4, and is diagonalized at the odd roots. Let

    e=tr(B²)/128,     D=diag(1 on the 32 singletons, 2 elsewhere),     M=HᵀDH.

The cost Q(1) of dirprice.md is the sum of cᵀMc on the eleven masks c. No reduction cap is needed for these four signs. For e≤28, 28<e≤32, and 32<e≤36 take E=28,32,36 respectively and impose Q(1)≥threshold(E,x) of theta4.py. At larger e keep the old threshold T alone. Take the maximum with T in each case.

## Comparison and Gaussian integration

Use the iid ternary comparison in finnermask.md with p=.38. For r=.391 one has on the real line

    0≤1−p+p cos(y) ≤ ∑_{j∈ℤ} exp(−r(y−2πj)²/2).

By periodicity and symmetry take y in [0,π] and keep just j=0,1. The checker uses the degree-20 cosine upper series, increasing 2π to 6.28320 in the second exponential, on a grid of step .01 through 3.15. The error of linear interpolation is at most 2·.01²/8 because the difference of the two-exponential sum and the actual cosine expression has second derivative bounded in magnitude by 2r+p<2. Indeed |(a²−1)exp(−a²/2)|≤1. This proves the inequality between grid points.

For t>0 set W=I+2rtM and s=2π²r. Represent exp(−t cᵀMc) as the expectation of exp(i√(2t) gᵀ D^(1/2)Hc) over a real standard Gaussian g. Independence gives the product of the real nonnegative characteristic functions just bounded. Integrating the resulting shifted Gaussian upper bounds by completion of squares gives

    E exp(−t cᵀMc) ≤ det(W)^(−1/2) ∑_{j∈ℤ^128} exp(−s jᵀ W⁻¹ j).

To bound the sum use W=L diag(uᵢ)Lᵀ with L unit lower triangular. Then 1≤uᵢ≤Wᵢᵢ≤h=1+16rt, since each pivot minimizes the quadratic form on vectors supported through i with i-th entry one, and W≥I. Also ∑ log uᵢ=log det W. In the exponent the i-th term is the square of jᵢ minus a shift depending only on earlier entries, divided by uᵢ. Sum in reverse order. For each shift the one-dimensional Gaussian sum is maximized at shift zero. Indeed the Fourier coefficients of the periodized Gaussian are positive by the Gaussian integral, and absolutely summable. Thus its log is at most

    2∑_{k≥1} exp(−s k²/uᵢ) ≤ 2/(exp(s/uᵢ)−1).

Replace s by s₀=2·3.14159² r. As a function of log u on [0,log h], 2/(exp(s₀/u)−1) is convex since each term 2 exp(−k s₀/u) of the geometric sum is convex for k s₀≥h. Use its endpoint chord a+b log u. The checker rounds both endpoint heights upwards and uses a lower bound on log h for the positive slope. Hence the log of the Gaussian estimate is at most

    128a − (1/2−b) log det W,     b<1/2.

## A determinant lower bound

Write d=2rt. First factor out I+dHᵀH, leaving the determinant of the compression of (I+2dB)(I+dB)⁻¹ to the 96 double-weight coordinates by det(I+UV)=det(I+VU). For a positive definite operator the log determinant of its compression is at least the trace of the compression of its logarithm. To see this, take the compression's orthonormal eigenvectors, expand them in the original eigenbasis and apply scalar Jensen on each vector. The logarithm in this case has constant diagonal by the odd-root basis. Thus

    log det W ≥ (log det(I+dB)+3 log det(I+2dB))/4.

For any c>0, log(1+cλ)/λ is convex decreasing on nonnegative λ, by its integral of 1/(1+uλ) over 0≤u≤c. Weight the eigenvalues of B proportionally to λ. Their weighted mean is e/4. Jensen therefore gives

    log det(I+cB) ≥ (128·16/E) log(1+cE/4).

The fixed-weight comparison multiplies the eleven-mask upper estimate by [2⁹⁸ p³¹(1−p)⁹⁷]^−11. The negative log of the resulting bound is at least score(E,t). Use Markov with threshold floor((score(E,t)−x−22)/t), maximizing over t=.10,.11,…,.25 separately for the three classes. Each signed list has a fixed class and there are fewer than 8·128⁴<exp(22) lists up to global sign, so the new test costs at most exp(−x).

## Summing the three exceptions to the first threshold

For a fixed ordered pair of signed positions, the numbers of ordered completions by two more signed positions with e>28,32,36 are at most 4200,800,16 respectively. For this count translate the first position to zero and multiply by an odd unit mod 256 to make the second a power of two between 1 and 64. These operations preserve e by permutation of the odd-root squared moduli. The enumeration in thetaenum.py computes e as the squared length of the autocorrelation row. Each unordered pair of positions contributes one to the lag at their distance and one at its negative, with an antiperiodic sign. Distance 64 mod 128 cancels. Folding the remaining distances to 1,…,63 with the appropriate signs gives e=16 plus twice the squared length of these signed counts.

Let T₀≥T₁≥T₂≥T₃ denote the three improved lower thresholds, each maximized with the old T, and T₃=T. Compute four() of dirprice.py first with T replaced by T₀. This bounds the contribution using

    max(Q(1),T₀)+L(h)

in the exponent together with the independent floor T_h for nonunit h, taking T_h=0 for 1111 in this notation. Indeed y in dirprice.md can now exceed 1 for exceptional lists, but then the cap at T₀ is active and the polynomial bound at 1 only increases. For each boundary i=0,1,2, restore the actual lower threshold on the exceptional signed lists. For a fixed h the absolute increase per such list before multiplying the amplitudes is at most

    G^max(Tᵢ₊₁+L(h),T_h) − G^max(Tᵢ+L(h),T_h).

This follows by truncating Q(1) successively at each threshold. With Cᵢ the three completion counts above, their total weight after averaging signs is at most 112² Cᵢ/4. Indeed bound the product of the four |rⱼ| by the average of rⱼ² rₖ² over its six pairs. For each fixed pair the two remaining signs and positions cost at most Cᵢ/4, while the original pair sums to at most 112². Use the same spectrum factors as before. The checker adds these increments, with outward rounding on each exponential difference, and keeps all other terms of dirprice.md.
