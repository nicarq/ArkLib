# A direct two-position bound on the honest L2 response

Use the original Challenge.lean fresh law, any fixed input and ordinary query. Hold a passing root proposal fixed, independently of the setup. Work on the unnormalized mass of first two successes and one prospective L2 proposal, using the periodic integer extension without requiring L2 passage. The following controls the *realized* squared deviation, not only the square of the conditional mean. It does not price the required 136-bit tail.

Use universal/marginal.md on all t<109 and discard its combined <2⁻³²⁰ exception. At a physical response cell p, let m count the products among these with a nontrivial marginal and a cell at p. They use distinct prospective mask rows. Only 128 field coordinates of each individual product are needed, so the partial single-slot rows also qualify. The component counts are on the input and fixed root proposal as in marginal.md. If a row can be zero outside the exceptional leaves while belonging to a comparison with a zero option, count it only if the nonzero comparison holds on the submeasure at issue. No conditional grid given other cells or rows, native lift or joint rank hypothesis is needed.

For each p with at least m such products the norms in L² of the fresh submeasure satisfy the following. D and M are the actual separate packed energies in columns.md.

    m          1     2     3     4     5     6     7    8    9   10   11   12   13   14
    D−4816   520   440   440   440   440   440   440  440  440  440  440  440  440  440
    M−4816  5118  3373  2440  1822  1394  1092   877  726  621  549  499  466  444  429

Use 9520 in either row at m=0. At column j take 64 plus the sum of the two D bounds at p=171j mod 512 and p+512 and the two M bounds at p=171(j−1) mod 512 and p+512. This bounds the L² norm of Yⱼ−19200 by the triangle inequality. In particular at m≥12 throughout, the mean weighted40 correction before division by .485 is at most 1876²·21200/(512·10⁹)<.146. The pre-mask base indicator may be included for free. No disjointness across columns is presumed. An alternate example is the dense arbitrary rank condition in universal/bipartite.md, which gives m≥12 after its root exceptions. The general table only needs the individual active counts.

## Joint damping on two actual positions

Set d(z)=D(z)−21.5−(−1)^z/2 and y(z)=M(z)−21.5 now with D(z),M(z) the scalar squares of weighted40. For two distinct rotations i,j in the same response cell expand dᵢdⱼ or yᵢyⱼ in characters. At frequencies h,l every row contributes the signed colex characteristic of the sum h vᵢ+l vⱼ where each v is the corresponding negacyclic permutation of a packed cell. Drop unchosen factors by absolute value. By AM–GM the product of the m chosen moduli is bounded by the average of their m-th powers. This lets us integrate a single *actual* packed grid for each summand, dropping the other prefix indicators. Since one packed cell uses 128 digits in a single plane, the field-grid density is ρ=(2³²/q)¹²⁸<1.00001. Comparison here is only on a nonnegative expression, outside the signed expansion.

For one colex cylinder with n optional sites and k draws, discard forced factors, use Jensen over cylinders on the m-th power, and Maclaurin on the absolute cosines. Writing θ=2π/256 and a_t=h vᵢ(t)+l vⱼ(t), each cylinder costs at most

    ∏_{t<n} exp(−mk sin²(θa_t)/(2n)).

Indeed |cos u|≤1−sin²(u)/2. The independent blocks of the grid are 32 singletons X and 48 pairs (X+Y,Y−X) up to order and signs, X,Y iid uniform −8,…,7. A block is read at most four times in this product. Thus Finner's inequality (Hölder one independent block at a time) bounds its expectation by the product of fourth roots of expectations with kernel

    G(a)=exp(−2mk sin²(θa)/n).

This kernel has nonnegative Fourier coefficients by the exponential series of cos(2θa). If the two contributing physical coefficients at t come from distinct blocks, they are independent. Fourier Cauchy thus bounds the factor before the fourth root by

    √( E G(h (X₁−X₁′)) E G(l (X₂−X₂′)) ),

where X₁,X₂ are the two packed coefficients and primes are independent copies. This applies to arbitrary relative signs. The distribution of a difference within one coefficient type is identical for either pair orientation.

At displacements other than 32,64,96 no t is shared within a block. At these three displacements exactly 32 positions over all 128 can use the same pair block. This follows by pairing index 16j+r with 64+16(4−j)+r for j=1,2,3 and 0≤r<16. Discard the shared factors at cost one. Put b=0 or 32 respectively. Each frequency leg has a product of n−b or more eighth roots, of which at most 32 are singletons and at most 96 paired. Take C_h and F_h to be the two difference expectations of G for singleton and paired respectively. An upper bound on one leg is

    U_h=max_{r=n−96,32} (C_h^r F_h^(n−b−r))^(1/8).

Indeed before discards the optional set contains at least n−96 singletons and discarding shared blocks removes no singletons. Any extra paired factors can be dropped, and the exponent is affine on a log scale. The two-leg total for d or y with Fourier magnitudes f_h is at most (Σ f_h U_h)². Fold frequencies by distance to 128ℤ since G is even of period 128. Sum over ordered distinct rotations using total weights 1248=3·416 for the exceptional displacements and 48512 otherwise, since weights w=1,2,2,2 repeat, Σw²=416 and Σw=224.

## Diagonals and parity

For d² and y² use the same one-site estimate with read count two, no shared discard, square roots in place of eighth roots and direct expectations of exp(−mk sin²(θhX)/n) in place of difference expectations. Maximize over the two pair orientations. For y² the real Fourier coefficients at 1 and 3 are negative. These contributions and their conjugates may be omitted before using absolute values because all characteristic factors for one position are real nonnegative at those harmonics for every history. Indeed |v|≤16 and 3·16<64.

For the removed parity term of d, any two distinct rotations with displacement outside 32,64,96 have absolute integrated characteristic ≤ρ·2⁻¹⁷ using only one chosen row. Take Cauchy in that grid and two independent draws of the chosen support. Grid orthogonality modulo two requires the support difference after summing its two rotations to be in the annihilator of the packed parity subspace, of dimension 48. The linear map summing two rotations has kernel dimension gcd(128,i−j)≤16 since negacyclic signs disappear. Conditional on the first support, at most 2^64 of the 2^98 second supports work. Take the square root. Hence the removed weighted parity term has L² norm at most √((416+1248+48512·ρ·2⁻¹⁷)/4)<21. Restore it by the triangle inequality.

Run python3 -B actual.py with original/l3 on PYTHONPATH. The first six cylinders use the displayed formulas, the remainder take all moduli one. The checks use the original certificate.py trigonometric and exponential bounds and earlier.py Fourier moduli. The printed component decimals are diagnostics only. The norms use rational operations and integer upward roots.
