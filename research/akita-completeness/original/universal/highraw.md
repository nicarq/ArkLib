# High response price from the 109 separate raw marginals

Fix any input and ordinary query in Challenge.lean. No support, native rank, query, shape or projection hypothesis is required. Let x be the contribution to the reached L2 response before decomposition using just the packed T₁ digit cells, with every other multiplier set to zero. Use the **same selected masks** and only decompose the actual response, never x separately. Let

    Q(x) = (1/512) Σ_{p<1024, i<128} wᵢ xₚᵢ².

Outside joint mass below 2⁻¹⁴⁴, Q(x)≤134986209. With T₁[109] excluded the bound improves to 106823789. Choose the version for one application before using the estimate. For any residual y making x+y the actual response, the actual mean high-plane energy satisfies

    average H ≤ (√Q(x)+√Q(y)+136√448)²/65536.

This is just weighted Minkowski and |h(z)|≤(|z|+136)/256. Thus with the remaining norm added inside the square, the contribution in isolation including all rounding is ≤3258 in the first case or ≤2711 in the second. The statement does **not** set that remaining norm to zero. Run highraw.py.

One may instead take any chosen subset of potentially active products among t<109, fixed given the root search, adding 109 by choice. For a products below 109, e of them needing the partial marginal in marginal.md (e≤8), and l=0 or 1 according to whether 109 is added, put

    T = (224/512)(687165 a+128·14336 l),
    L = (22500 a+40000 e+917504 l)/2,
    Q* = ceil((21/40)(105L+5T/4)·12/11).

Then Q(x)≤Q* for that version, at the same price. For example without 109 using 4, 8, 16 full products gives Q* of 3567045, 7134090, 14268180 respectively.

## A frequency estimate with only 128-wise independence

For each t<109 use the good leaves of marginal.md before imposing L1 passage. For one odd root ω of X¹²⁸+1 write S for the sum of |Xₛ(ω)|² over the 128 packed cells of this product. For a uniform radix-16 digit grid the real and imaginary components of each evaluation, centered by subtracting their means, jointly have directional Gaussian proxy 2380 I₂. Indeed each digit is a constant plus the sum of independent fair bits of weights 1,2,4,8, giving proxy 85/4 by cosh. Apply the transpose of packing to the real sinusoid of any unit phase. Its original squared norm is 64, and the singletons in [0,16) and [64,80) contribute exactly 16 since paired phases differ by a quarter-turn modulo π. All other squares count twice. Thus the transpose squared norm is 112. The packed mean has norm squared 56 and the unmodified sinusoid norm gives squared evaluation ≤3584.

By the auxiliary Gaussian calculation of l3/shape.md, for 0<t<1/4760, r=1−4760t,

    E_grid exp(tS) ≤ r^−128 exp(t·128·3584/r).

For full marginal products use Chernoff directly at t=10⁻⁴ and S≥128·22500. For partial products use the 64th raw moment at S≥128·62500. Every monomial in S^64 depends on at most 128 field words (the digits of a given word need no independence here). Thus on every good leaf this moment equals that for independent uniform field words. Only now apply the density bound (2³²/q)^2048 to the nonnegative moment, then bound the grid moment by 64! t^−64 times the preceding exponential estimate at t=43·10⁻⁶. Both exceptional prices are below 2⁻¹⁶¹ before density. Use 64 conjugate representatives and all 109 products. On zero products the conclusion is immediate. The same good leaves give individual squared energy ≤687165 at cost 2⁻¹⁵² per product before density by marginal.md.

## The common mask

At fixed original X₂ form the linear map A from the fresh L2 mask tuple to x with each output scaled by √(wᵢ/512). The trace of AᵀA is ≤T by the energy bound and the alphabet ceiling for 109. For every odd frequency the sum of squared multipliers across positions p and rows is at most 128(22500a+40000e+917504l), since a single packed cell has |Xₛ(ω)|²≤64·14336. Each L2 mask transforms to just one number at this frequency, common across p for its row. By Cauchy in the mask rows, summing over p and using Parseval gives the operator bound L after inserting the maximum output squared weight 2/512. This holds also for the product that wraps across a row boundary.

The 21/80 directional proxy of l3/shape.md on all the fresh masks gives

    log E exp(t Q(x)) ≤ −T log(1−(21/40)tL)/(2L),

by the chord of the Gaussian determinant. If L=0 then Q=0. Otherwise choose (21/40)tL=11/12, use log 12<5/2 and Markov at Q*. The charge is below exp(−105)<2⁻¹⁴⁹ before L2 selection. The earlier rank and spectral events require no L1 selection factor. The L2 mask price uses the prospective law at fixed reached X₂ followed by the factor below 1.01 from carry/argument.md. The checker adds the earlier charges.

For the whole response the same proof applies if T and L are enlarged. For example, for each additional packed cell charge its actual energy times 224/512 to T and its largest squared evaluation on the odd roots times 2/512 to L. A bound on their aggregate at one common frequency also suffices. A deterministic alternative for a cell whose logical coordinates have magnitude ≤b charges 224b² for energy and 14336b² for the squared frequency, by the same transpose calculation with 112. The next note uses such tests directly before the selected L2 nonce. These bounds alone have no implication for an L3 admission probability.
