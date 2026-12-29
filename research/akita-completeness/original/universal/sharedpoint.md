# Retaining the projected L1 mean in every phase

Use the hypotheses and earlier exclusions of [freepoint.md](freepoint.md) for either sign of the full centered response χ of [linearcombo.md](linearcombo.md). This gives the following upper bounds on log E exp(λχ) on the same honest submeasure, with no tilt on other quantities. All inputs and ordinary queries are allowed at a returned root proposal satisfying the weak lift. Run [sharemean.py](sharemean.py) and [sharedpoint.py](sharedpoint.py) after [projectedmean.md](projectedmean.md) and [skewphase.md](skewphase.md).

| abs(λ) | 2.8 | 3 | 3.2 | 3.3 | 3.4 | 3.5 | 3.6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| T | 110 | 110 | 135 | 135 | 135 | 155 | 155 |
| log bound | 15.05 | 16.81 | 19.51 | 21.86 | 24.56 | 27.56 | 30.86 |

Thus the additional exclusion |χ|>36.25 costs less than 2⁻¹⁴² by Markov and the two signs at 3.6. As in freepoint.md one can use the earlier marginal version with the original [complete.md](complete.md) exception. These estimates by themselves do not bound a matrix excess.

## A smaller shift bound

In the shift estimate of projectedmean.md use H=1.697, with the same J, E_h, J_h and v_h as there. For each odd h put

    d_h(b)=Σ_c |(J_h*J_h)_{bc}|,     d′(b)=max_{h≠±1} d_h(b)

with frequencies modulo 256. Then ‖J_h v_h‖²≤Σ_b d_h(b)|v_h(b)|² by the arithmetic mean inequality. The checker verifies upper bounds on these coefficients, those for h=1 at least as large as the other upper bounds at each b. By conjugacy just h=1,3,…,127 suffice. In a lane bounded by one the frequency pair ±1 uses at most z=2/(128² sin²(π/256)) of the total allowance 128² on the sum of squared transforms. Thus use the checked upper bounds in

    H ≥ (1/16) Σ_b [z d₁(b)+(1−z)d′(b)].

The checker uses the trig data of projectedmean.md with each absolute value rounded up using an integer square root. Each computed row sum is below three, so the computed J_h has norm below two. The same entry errors as there give operator error below 10⁻¹¹ at J_h and absolute entry error below 5·10⁻¹¹ at its Gram. The added 10⁻⁷ per row covers the 16 entries. Consequently both the proxy norm and trace of W in projectedmean.md are at most

    T_W=.0851(16n+27)/1067.

## Which weight can move

In the notation U,m,e,W,D,R there let B=‖m+W‖². On the weak lift W omits the row-109 summand at the twelve quotient columns. Every raw T₀ letter in W has already been replaced by its unconditional grid mean. Thus B is fixed by the information preceding T₀ in [response.md](response.md) together with the prospective L1 masks. It does not use the L1 point. In particular none of the actual high-product coordinates touching those twelve columns is required. This definition by substitution can be used also on the true readings before the T₀ grid comparison. It leaves all earlier tests on the original observations.

Retain exp(aB) for any needed a≥0 in every phase integral of freepoint.md. Use the first 640 big slots as in linearcombo.md. This extra factor is unchanged through the five grid rows, removal of unused characteristics, the partial Y comparisons, the 43 interior openings and the low grid. These last two comparisons hold at the given prospective L1 masks and prefix, with the same previous restrictions on the original path. Remove mask screens only upon taking their upper bounds. After dropping the exposure the additional point price of freepoint.md is still separate. After the low grid the only remaining phase terms use the donor law, site choices and the first 256 slots. At fixed prefix, D₀ and substituted B₀ integrate the fresh prospective L1 masks. Thus the added log price inside each phase is at most

    C(a)=aN/(1−2aT_W),     N=.345+T_W,

whenever 2aT_W<1, by Gaussian linearization on m+W. This argument integrates a positive factor before the seven-row marginal step. In particular it can also be used with the V weight of linearcombo.md, which is fixed by the retained prefix in that calculation. No mask or opening is fixed after asserting its fresh law.

## Transferring the price

Use the same w=.90, r=⌈1000 K(abs(λ))/T⌉/1000 and v=1−r as in freepoint.md with T from the table, and the phase estimates of skewphase.md. Let t denote the rate called response in freepoint.md, inside its v factor. Insert exp(aB) on the phases and exp(−raB/v) inside the v factor before splitting. The product with the external weights is one. After the suffix, late, screened opening and point comparisons write f for the omitted fraction of projectedmean.md. Apply its Hölder step, putting the entire negative compensation into the included fraction 1−f. The omitted argument is unchanged.

Put K=t/(1−f−.0162t), E=.286. For 0<p<1 the included log estimate after integrating T₀, before the masks, is

    K(.17+E/(1−p)) + [K/p−ra/(v(1−f))] B.

Choose a=K v(1−f)/(p(1−fv)). This makes the coefficient of B equal to a. The two weights on C(a) sum to 1−fv. Consequently the combined price of this included part and the additional phase charge, divided by v, is at most

    (1−f) K [.17+ E/(1−p) + N/(p−d)],
    d=2K T_W v(1−f)/(1−fv).

For d<1 the minimum over d<p<1 replaces the last two terms by (√E+√N)²/(1−d). This is share(t,n,v) after adding the omitted term and minimizing over the same finite f and remainder trials as before. It includes the extra phase fee, so the checker retains just the previous .071 allowance and the new phase price separately. Every transfer uses n chosen before observing setup. No partition of the random histories by a later optimization is used.
