# Testing a proposed L2 invariant before using it

This is an exact result on a comparison distribution. It supplies **no failure lower bound on Akita**. It rules out closing [the 692 test](weightedlow.md) by replacing all middle digits by independent uniform radix-16 digits at the required tail scale. [The revised price](spectralbase.md) removes the 692 requirement.

For the reference pair Yⱼ use two independent packed planes at each column j, with independence also across columns. Use w=60 for j<240, 25 otherwise. Let

    T(c) = Σⱼ wⱼ (Yⱼ−c)₊².

The [integer checker](middlemodel.py) proves

    Pr[T(9568) > 21200 · 692²] > 2⁻¹³²,
    Pr[T(9632) > 21200 · 1013²] < 2⁻⁴¹⁶,
    Pr[T(9632) > 21200 · 1092²] < 2⁻⁵¹¹,
    Pr[T(9632) > 21200 · 1168²] < 2⁻⁶⁰⁹.

An actual bound on the original law is still required. The reference has no shared masks, prior passage restrictions or dependence on the setup. Run `python3 -B middlemodel.py` in this directory. The counts for one pair are [the coefficients](orderprice.md) at n=2, with total 2¹⁰²⁴.

## Lower bound

Use U=21200·692², D=1970·10⁶, L=10¹¹, r=2085/L and x=T(9568)−U. Set

    f(x) = 4 x(D−x) (L+59x)² / [D² (L+59D)²].

This function is nonpositive outside [0,D] and between zero and one on that interval. For a single summand t of T, write ⌊256 r t⌋=256i+j with 0≤j<256. Use

    a(t) = 2^(i−48) floor(2^(48+j/256)) ≤ 2^(rt).

The pointwise lower bound for the event indicator is

    2^−⌈r(U+D)⌉ · f(x) · ∏ⱼ a(tⱼ).

On 0<x≤D the factor apart from f is at most one. Everywhere else the expression is nonpositive or zero. Take the expectation exactly, using the moments of degree 0 through 4 for each summand with weight a. Multiplication by binomial convolution takes moments of their sum. Include the translation −U once, expand f, and check the final signed integer against 2⁻¹³². No cancellation of lower and upper numerical approximations is used.

## Upper bounds

Take r=2700/L, c=9632. Use the ceiling at the exponent step and replace the mantissa floor by that floor plus one. This gives an upper bound for the exponential moment. Use the product across 512 columns and Markov at 2 raised to ⌊r·21200·u²⌋. In both checks the 48-bit mantissas are verified by integer 256th powers. The stated bounds need neither floating point nor a numeric optimizer.
