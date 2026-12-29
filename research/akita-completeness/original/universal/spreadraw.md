# Raw rows from support-dependent ranks on the native matrix

Apply the fourth-moment estimate of [diagonal.md](diagonal.md) to a different class. Choose h of sources 24 through 28 and take their 10h products jointly. There is no conditioning on a later mask or observation. Let I be the set of all T₁ indices supplying digits to the chosen sources, including both partial ends. For a nonempty S⊆I write k=|S|, G(S) for the native indices whose digits enter those products, and

    dⱼ(S) = 2048·|G(S)| − scalar rank of the G(S) native rows on big columns [j,2560).

At each S require **one** of the following inequalities, with a free choice of which one is used:

    8300k − 32d₆₄₀(S) ≥ 550,
    8300k − 32d₂₅₆(S) ≥ 20480h + 550.

Then the 10h products jointly have variation from uniform **below 2⁻⁴⁷⁶**. Only native matrix ranks occur. For example take four consecutive sources. It suffices for the 769 touched native rows to have rank at least 768 on each sign outside the prefix of 256, with full ranks there for any 17 active indices, and full ranks outside the first 640 for any nine active indices. For three consecutive sources it suffices for the ≤583 touched rows to have full ranks outside the first 256 with full ranks outside 640 for any seven active indices. The checks on smaller supports follow by containment. These examples permit the native map to use no setup beyond the first 1024 slots. In particular the tests differ from an assumption that the whole T₀ can be corrected beyond the setup used in T₂. Run [spreadraw.py](spreadraw.py).

## Proof

Write Y for all the T₁ products indexed by I, P for the first 256 setup positions, and Z for the 10h outputs. Fix P for the moment. For any target list y, let Z(U,y) be the outputs computed from its digits. This is linear in the setup for fixed y. Insert the normalized Fourier expansion of the indicator of Y=y, and sum over y. The summand of zero frequency is the law replacing Y by independent uniforms while keeping the same setup. For any other frequency μ denote the set of its nonzero components by S.

For a single t and nonzero μₜ take the product fₜ(P,μₜ) of the one-word suprema in diagonal.md over 185 complete groups of 256 words entirely inside row t. These groups are disjoint across rows. The calculation of that note gives

    E_P ∑_{μₜ≠0} fₜ(P,μₜ) ≤ q^2048 · 2^(−6.277·185·256/4) < 2⁻⁸⁷⁸³.

Thus except on a common P event below 2⁻⁴⁷⁷ all row sums are ≤2⁻⁸³⁰⁰. No independence across t of these functions of P is needed.

First use the first inequality on supports assigned to it. At fixed setup through 640, the touched native words are uniform on an affine space of codimension d₆₄₀(S). Expand this affine restriction relative to the unrestricted uniform law using its annihilator, at cost q^d₆₄₀(S) terms of modulus one. Every extra phase is linear in the native words. For each term the expectation of the Y character has absolute value at most the product of the fₜ: each selected native word contributes digits only to its designated row. Other words contribute at most one. At fixed y and this setup prefix, Z(U,y) is fixed. Hence the signed contribution to any bounded test after summing the frequencies of this support is at most

    q^d₆₄₀(S) · 2^(−8300k).

The sum over y cancels the normalization of the indicator expansion.

For a support assigned to the second inequality, estimate instead the character coefficients on Z, keeping only P fixed. For fixed y the extra character of Z(U,y) is linear in U. At each attainable value of the touched native words its conditional average either vanishes identically or is a constant phase times a linear character of those words, by an affine section of the native map. The preceding argument then gives q^d₂₅₆(S) · 2^(−8300k) on every output frequency, including zero. Parseval and Cauchy on the output space now cost at most q^(1280h/2). Both kinds of supports cost below 2⁻⁵⁰⁹ in total, using at most 2⁴¹ subsets. On bad prefixes bound the full difference of conditional probabilities by one.

Finally the ideal uniform Y products give independent hashes for each chosen source through one private full product per row, as in diagonal.md. Hold all the other ideal Y values fixed before hashing. This costs at most h q^−384 and proves the claim.
