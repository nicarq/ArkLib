# A directional comparison for the actual prospective L2 masks

Use StockSampler.laterMask on the 2⁹⁸ colex prefix with independent signs and StockSource.response at level two. In one cell let x_b be any real 128-vectors held before this proposal. Write C_b for negacyclic multiplication by x_b and W for the diagonal with (1,2,2,2) repeated. With G an independent standard real Gaussian vector and c_b the actual masks define

    Q = ‖√W ∑_b C_b c_b‖²,   H_b = ‖C_bᵀ √W G‖².

For each k the following constants apply to the unnormalized joint Lᵏ norms. The vectors can depend arbitrarily on the prior law. A prior restriction of any mass can be retained. For a later passage event drop its indicator on the left to apply the estimate.

    ‖Q‖ₖ ≤ ∑_b γ_b ‖H_b‖ₖ.

Use the first column of constants with the true H_b. The other columns are for the larger bounds on H_b specified below. The final two output columns for four groups appear in [compression](../inactive/compression.md). Divide all entries by 10⁶. A one-row entry requires that all other x_b be zero.

    k   actual H   two groups   two groups one row   trace    trace one row
    4    245872       245872           239512         245872       238792
    6    245872       245872           236012         245872       234615
    8    245872       245872           233831         245872       231537
   10    246144       245872           233454         245872       230178
   12    247167       245872           234749         245872       230748
   14    250215       245872           236847         245872       232615
   16    250694       246000           238780         245872       234703
   18    251540       246682           240045         245872       236283
   20    252928       247488           240568         246470       237141

Run python3 -B direction.py. In the output the second and third entries are intermediate parameters 100θ and N. The arithmetic checking the bounds uses rational numbers or integers throughout.

## Directional moments

Put D₀=1 and Dⱼ=(2j−1)!!. Let a_d=A[d]/2⁹⁸ be the maximum probability that a given d-set lies in the support. The colex prefix is closed under replacing one site by an earlier unused site. For that replacement on a required set, exchange sites on each support containing exactly the later site and retain supports containing both. This is injective and proves the maximum for [0,d). Inclusions counts the colex pieces as in [shape](../l3/shape.md). A complete piece of k remaining taps in [0,n) has binom(n−d,k−d) choices when k≥d, and no choices otherwise since n itself is absent.

For one mask set

    Lⱼ(z) = E_c ⟨z,c⟩^(2j)/Dⱼ,    H=‖z‖²,    p_i=z_i²/H,    S(p)=∑_i p_i².

For H=0 omit the row. For integer r≥0 define F_{j,r}(p) on the probability simplex by drawing j independent sites with probabilities p. If the multiplicities are n_i and d sites occur, take the mean of

    a_{r+d} / ∏_i D_{n_i}.

Expansion over the independent signs gives Lⱼ(z) ≤ Hʲ F_{j,0}(p). Indeed only even exponents survive and (2n)!=2ⁿ n! D_n. The checker bounds F simultaneously by a constant u_{j,r} and by a_{j+r}+b_{j,r} S(p). The arrays upper and slope store these bounds and slopes in units of 2⁻⁹⁸.

Here are the recursions for j≥2. Peel one site of probability x, write y=1−x, and let T be S for the renormalized remaining sites. Then S=x²+y²T. When that site is drawn l times it contributes D_l in the denominator, and r increases by one when l>0. Set P_l=binom(j,l)xˡ y^(j−l). By induction on the number of sites, including the same-j child if l=0, it suffices that

    u_{j,r}(1−yʲ) ≥ ∑_{l≥1} P_l u_{j−l,r+1}/D_l,
    b_{j,r}(x² + (y²−yʲ)T) ≥
        ∑_{l≥1} P_l [(a_{r+j−l+1}+b_{j−l,r+1}T)/D_l − a_{r+j}].

For x=1 any T works since only l=j occurs. For j=0,1 the bounds are the exact constant a_{r+j}. The second inequality is affine in T so check T=0,1. These are polynomial comparisons on [0,1]. In the degree-j Bernstein basis x² has coefficients binom(l,2)/binom(j,2) and y² has their reversal. Function positive certifies nonnegative Bernstein coefficients after recursive midpoint subdivision. It multiplies all child coefficients by the same power of two. Search keeps an already certified upper endpoint at each step.

## A Gaussian collision estimate

For one x fix z=Cᵀ√W G, Σ=Cᵀ W C, H=‖z‖². Write

    d_i(s)=2^(s−1)(Σˢ)_{ii},   p_s=∑_i d_i(s),
    Φ(t)=E exp(tH)=exp(∑_{s≥1} p_s tˢ/s),   h_k=[tᵏ]Φ(t).

Here p_s are trace powers, unrelated to the simplex coordinates above. Gaussian tilting gives covariance Σ(I−2tΣ)⁻¹. Thus

    E Hᵏ = k! h_k,
    E H^(k−2) ∑ z_i⁴ = 3 (k−2)! ∑_{r,s≥1,r+s≤k} h_{k−r−s} ∑_i d_i(r)d_i(s).

We bound the second expression by 3 k! h_k/N. The choice of N uses two comparisons on the diagonal products.

* Since the negacyclic shift by four commutes with W and C, the diagonal of Σˢ has period four. Hence ∑ d_i(r)d_i(s) ≤ 4 p_r p_s/128.
* By spectral decomposition d_i(s) is log convex in s. Thus d_i(r)d_i(s) ≤ d_i(1)d_i(r+s−1). Also d_i(1)≤2‖x‖² and p₁=224‖x‖². This gives ∑ d_i(r)d_i(s) ≤ (8/7) p₁ p_{r+s−1}/128.

Use the second comparison if r=1 or s=1. Otherwise use the fraction θ of the second comparison and 1−θ of the first. Expand h_k over multiplicities c_j≥0 with ∑ j c_j=k, using weights ∏(p_j/j)^{c_j}/c_j!. Then h_{k−r−s} p_r p_s has weights multiplied by r s c_r(c_s−1{r=s}). With u=c₁, v=k−u, Z=∑_{j≥2} j² c_j, the diagonal sum including the h factors is at most the sum of h_k weights times

    [(8/7)(u(u−1)+2uv+θu(Z−2v)) + 4(1−θ)(v²−Z)] / 128.

Indeed for r,s≥2 there are j−2 ordered splits with r+s−1=j. The bracket is affine in Z, with 2v≤Z≤v² and v≠1. Function weight takes the larger endpoint, maximizes over u, and chooses θ in hundredths. Divide 128 k(k−1) by the maximum bracket to get N.

## Larger Gaussian bounds

Alternatively split the real Fourier planes into m=1, 2 or 4 disjoint groups stable under W. Explicitly each group must be closed under conjugation and adding 32 to the frequency index modulo 128. Write T_a=224‖x_a‖² for the projected vector x_a. The covariance respects the same decomposition because C is diagonal in the complex Fourier basis. Its restriction to each group is repeated twice up to real orthogonal conjugacy. Indeed each quartet of complex indices i,i+32,i+64,i+96 has a disjoint conjugate quartet because 2i+1 is odd. Their restrictions have the same eigenvalues. Thus the trace on a group is T_a, its largest eigenvalue at most T_a/2, and

    Φ(t) ≤ Φ*(t) = ∏_a (1−tT_a)⁻¹

coefficientwise, by comparing the trace powers in the logarithm. Substitute h_k*=[tᵏ]Φ*(t) for h_k on the right of both Gaussian comparisons. In particular m=1 uses the trace bound k! (224‖x‖²)ᵏ.

The diagonal d_i(1) on group a is at most T_a/112 by the original diagonal calculation for x_a. The higher d_i(s) on that group are at most T_a^{s−1} times this. Write V_a=T_a/(1−tT_a). The series of ∑_i d_i(s) over s≥1, multiplying by t^{s−1}, is bounded above by ∑ V_a. The corresponding series at each i is bounded by ∑ V_a/112. Therefore the fourth-moment generating series divided by three is bounded by

    Φ*(∑ V_a)²/112 ≤ (Φ*)″ m/[112(m+1)].

This holds coefficientwise since (Φ*)″=Φ*((∑ V_a)²+∑ V_a²) and m∑ V_a²−(∑ V_a)² is the sum of squared differences. Each V_a−V_b has coefficients all of one sign. Use N=224, 168 or 140 respectively, and replace ‖H‖ₖ by (k! E_prior h_k*)^(1/k).

## Assembling rows

For each j from 1 through k use q=a_j, u=u_{j,0}, b=b_{j,0}. Apply convexity of v↦v^{k/j} on [q,u] to the smaller of u and q+bS(p). After multiplication by Hᵏ and Gaussian integration, the two moment comparisons imply

    E_G Lⱼ(z)^{k/j} ≤ k! h_k [(1−λ)q^{k/j}+λu^{k/j}],
    λ=min(1,3b/(N(u−q))).

When u=q take just q^{k/j}. The same formula uses h_k* with its own N. The checker rounds each fractional power up in units of 2⁻¹⁴⁴ by integer comparisons. Bound the bracket by γᵏ simultaneously for every j. For a single nonzero row only j=k is needed.

Finally integrate the auxiliary Gaussian identity for the scalar product of G with the response after √W. Expand its 2k moment over independent masks, divide by D_k, and omit the odd terms by symmetry. The result is

    E Qᵏ = ∑_{∑ j_b=k} binom(k; (j_b)_b) E ∏_b L_{j_b}(C_bᵀ√W G).

Hölder with exponents k/j_b on the prior and Gaussian law yields the claimed estimate by the multinomial theorem. No independence of the prior x_b vectors is used. Different choices of the Gaussian bound per row are allowed.
