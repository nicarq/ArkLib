# Split L4 exterior trace without a λ₂ or E₂ hypothesis

Use [extprice.md](extprice.md) and its notation on any repeated nonzero native block and any ordinary query. With one joint exclusion of probability below 2⁻¹³⁹, for the same original reached submeasure as there,

    log E 1_good exp(96·10⁻⁹ (54.25 E_X−1090000000)) ≤ L.

    nonzero m       0       2       4       6
    L            15.75   12.12   11.87   11.24
    matroid m                    10.15    9.04

Here m counts early F[t] nonzero products per residue modulo eight, **restricting to 5≤t<65**. The last line additionally uses the two independent lists on each sign from matphase.md. The condition can be imposed as an indicator on the returned root mask. The first entry has no condition on any earlier data. For a sufficient fixed-input condition use the whole-slot test in boost.md on these eligible rows, paying its additional root exception. That cost fits the same total. For instance dense repeated blocks give at least six such eligible rows in each class from 5 through 59. There are no λ₂, E₂, matching-slot or lift tests in this estimate. Only the trace contribution is controlled, leaving the conditions on the actual L3 response, the split comparison, the L3 quadratic or shape terms, late opening and range terms outside the claim.

Run schurtrace.py with ../l3 in PYTHONPATH. This checks earlytrace.py as well and uses the rounded W prices of cohort.py, exboost.py and matphase.py. It is enough to run the latter two drivers for the relevant row of the table. All reported log ceilings are certified using rational inequalities; the choice of trial b uses floating point only to suggest a positive integer for subsequent exact checks.

## Shape information purchased before the L2 masks

Let C be rows 0 through 15 of X₂ and D rows 16 through 29. Use the full weighted response maps A_C,A_D on those masks, with squared output weights wᵢ as in extprice.md. Their trace squares are 224 times their respective packed energies. On an energy bin with E_C≤e use

    ‖A_C A_Cᵀ‖ ≤112 e.

Indeed the Gram on the mask side commutes with simultaneous signed cyclic shift by four, since the logical weights have period four. The shift raised to 32 is −I, so the largest eigenvalue has multiplicity at least two. The bin probabilities were proved in earlytrace.md.

For D we use

    E_D≤81000000,    ‖A_D A_Dᵀ‖≤1100000000.

The first follows from marginal.md for T₁ and the ceilings 14336 each on 264 remaining nonbinary suffix cells and 224 each on 384 binary cells of row 29. The rest is padding. The second follows by the norm argument of highraw.md. At each odd frequency sum the squared evaluations of all the cells and multiply by two. All first 109 products have the full marginal option there, since any touching row 65 through 108 has a whole active native product here. Thus charge 128·22500 per product. For 109 use each of the eight groups of 16 positions of aperture2.md, which supply the full 256 field words on that segment. The group contributes ≤16·77000 by the same Gaussian bound at 135·10⁻⁶ with tail below 2⁻¹⁷⁰ including density. Take the union over eight groups and 64 conjugate frequencies. For the remaining cells use the additional quartet charge 389270238 proved in [suffixcap.md](suffixcap.md). This proves the D bounds. Importantly the subset of cells in D only decreases the sum at each frequency. No monotonicity of Gram norm under deleting arbitrary cells is used.

Take all these restrictions as indicators. The prior costs are <2⁻¹⁴⁰ from marginal.md including the raw allowance in C, <2⁻¹⁴⁴ from highraw.md, <2⁻²⁴³ from aperture2.md, 512·2⁻¹⁷⁰ for the 109 segments, and <2⁻¹⁶⁰ for the X₁ energy bound. Include the extprice.md image exceptions, the W comparison costs and any stated root exception. The total remains below 2⁻¹³⁹.

## Conditioning the low comparison on the complementary masks

Set s=54.25·96·10⁻⁹. Let W be the sum of the two low response energies centered at 1024·9632. Let H be the actual high-plane energy. Replace the selected L2 proposal by a fresh one at price 1.01, retaining passage until after using all inequalities that require it. For fixed reached X₂ write c,d for the two independent mask subtuples in C,D. At fixed c,

    E_d exp(sW/w) ≤ F(X₂),      log E_X₂ 1_good F(X₂) ≤ Wprice(s/w).

Here Wprice uses the table in schurtrace.py. To obtain the first assertion use the nine partwise Hölder factors in cohort.md, with the integer digit extension, expanding each component in Fourier series. Every chosen T₁ product lies completely within D, including the wrap of 108. Thus c contributes only unit phases to these frequencies. Drop all such phases in absolute value and all uncounted d factors as in cohort.md. The resulting nonnegative product of powers of partwise majorants is F and no longer contains c. To bound its prior integral, apply the same Hölder weights again across the parts, then the replica calculation of cohort.md, boost.md or matphase.md. This is exactly the whole-cohort bound. The .011 allowance in those W prices can be retained even though we separately pay the full 1.01 on the fresh L2 law.

## High response and the order of integration

At each bin choose b>0 and c_b from earlytrace.md. On passage,

    bH ≤ ‖A_C c+A_D d‖² +224·1024 c_b.

Write H* for this upper bound after dividing by b, defined on all proposals. Choose w,h>0 and a=w+h<1. The image factor uses the remaining weight 1−a by outer Hölder. In the other factor apply Hölder to d at fixed X₂,c,

    E_d exp((s/a)(W+H*)) ≤ F(X₂)^(w/a) (E_d exp(sH*/h))^(h/a).

For the next integral use κ=.2625. Set

    u=2κs·1100000000/(bh),     v=2κs·112e/(ba(1−u)),    φ(x)=−log(1−x)/x.

Require 0<u,v<1, as checked. The bound after averaging c is

    E_c (E_d exp(sH*/h))^(h/a) ≤ exp(M(e)/a),
    M(e)=(s/b) [224·1024 c_b+58.8 (81000000 φ(u)+e φ(v)/(1−u))].

Indeed for y=A_C c and z=s/(bh), Gaussian linearization of exp(z‖y+A_Dd‖²) and the directional mask proxy give the determinant factor det(I−2κz A_D A_Dᵀ)^(−1/2) and exponential of z yᵀ(I−2κz A_D A_Dᵀ)⁻¹ y. Use the determinant chord and the resolvent upper bound I/(1−u). Raise to h/a before integrating c with the same directional estimate and zero translation. This gives the displayed expression since κ·224=58.8. Only D pays the smaller Hölder weight h in the first denominator.

## Summation over bins

Let e_k be the ceilings of earlytrace.md and use successive bins through 100, with e₀ interpreted as minus infinity. The masses p_k are at most one on the first and 2 exp(1−k) thereafter. Since E_C≤230080000 on the good measure the bins exhaust it. For any consecutive set J of bins use common w,h but vary b freely by bin. Hölder on X₂ applied to F^(w/a) and exp(M/a), followed by the outer power a, yields the log charge

    w Wprice(s/w) + h log Σ_{k∈J} p_k exp(M(e_k)/h).

This explains the use of the marginal W price without conditioning on the energy bin or on the other mask tuple. Add .01 for selection, the centered T₂ price (1−a) images(s/(1−a)), the centered opening(s) of extprice.md and the same deterministic centering cost, including the 512 cells at means. The point integral is taken first, uniformly in X₂ and the masks. The T₂ price only uses its own prior submeasure after dropping other indicators.

Use (w,h)=(.62,.28) through bin 20 and (.53,.42) thereafter. At m=0 take (.58,.38) on the second interval. With nonzero-only m=4 or 6 take the m=2 W bound on the second interval. Sum the two exponentials. At nonzero m=2 one can instead use (.55,.36) throughout at log cost 12.49. No comparison conditions on the later shape or spectral information are needed to derive any of these prices.
