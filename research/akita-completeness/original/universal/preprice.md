# A pre-L2 test for the whole realized L3 response

Use the unmodified fp32 direct law of Challenge.lean. This separates a remaining **pre-mask** question from the realized L2 masks and their first passing selection. No conditional independence of response and images is required. It is useful at sparse occupancy. At dense occupancy the numbers expose a large gap.

At the actual history through X₂ read the original T₂ and O₂ (with the L2 point), before the L2 masks. For each column j of X₃ let Eⱼ bound the sum of their actual packed energies plus 224 at 80≤j<272 to cover the binary suffix. Choose sⱼ=2, or 1 if one of the two input columns j,j+512 of X₂ is identically zero. With both zero simply charge the unconditional price C(Eⱼ) of l3/review.md.

Choose an available first-plane bound n. In every case n=9520 is deterministic. On the dense input family of bipartite.md use n=1776. Under the two-product hypothesis throughout orbits.md use n=4470, from 4358+112. These examples ensure

    (1/1024) Σₚ (Dₚ−4816)₊² ≤ n²

outside joint mass below 2⁻¹³⁹, including the root exceptions under the stated sufficient conditions. When the two-product marginal is supplied as an outside hypothesis its exceptions have to be added. The RMS test makes no statement about any conditional response law at fixed E.

## Sufficient test

Choose one common nonnegative integer a. Each j can have its own nonnegative integer Lⱼ. Put Bⱼ=price(Eⱼ,a,sⱼ,Lⱼ) in preprice.py. For each j let Aⱼ be the linear map from the whole tuple of L2 masks to both raw response cells at this j with output weights √w as in l3/shape.md, with nothing deleted. Form

    G=(1/512) Σⱼ Lⱼ Aⱼᵀ Aⱼ,
    R=ceil((21/40)(105·‖G‖+5·tr G/4)·12/11).

Choose all the data above before the L2 mask, with n and its applicable theorem fixed before the draws used by that theorem. Use the following sufficient pre-mask test

    (1/512) Σⱼ Bⱼ / 10⁹ + a n²/(4·9520²) + R/10¹² ≤ 39/40.

The probability of reaching L3, passing this test and exhausting that level is below 2⁻¹³⁸, by the estimates below. No shape or rank test is assumed on the image readings themselves. This statement **does not price failing the pre-mask test**.

For common E,s,L it is convenient to use the unweighted matrix G₀=(1/512)Σ Aⱼᵀ Aⱼ. Its quadratic is Q of highraw.md on the whole response. The following bounds on Q via G₀ suffice. The checker returns its L and B and the largest Q allowance certified for these coefficients. It is enough to have the indicated threshold for the unweighted R computed on G₀, multiplying by L before applying the integer ceiling if necessary. The table rounds further down.

    E                   0        5000      10000      15000      20000      25000
    s=1 deterministic  any       any        any    489077783  173050113
    s=2 deterministic 3312483   1623148    858392    460923     205239
    s=2 n=4470       32767385   5986547    870826    503480     296275     169051
    s=2 n=1776       52115356  35501297  12923808   2645030     769440     211681

In particular when s=1 and E≤10000 everywhere the supporting calculations need no stochastic estimate or earlier projection. The sparse support counts of universal/sparse.md alone do not imply these conditions. The large-E priced amounts are small. For example at E=25000, even the dense RMS row allows only 211681 at the printed coefficients, whereas the **fresh mean** of Q on just ten full active grid products with 128 cells and squared cell mean 4816 is at least 373,240. This scale comparison uses mask weight 31, output weights ≥1 and row sign cancellation. Its precise value depends on the colex positions. The linear price is thus too expensive for the dense regime at present.

## Proof

At a passed L2 proposal let D=Dⱼ+Dⱼ₊₅₁₂ be first-digit energy, M the weighted sum of the squares of the other two digits and Qⱼ=‖Aⱼξ‖² with ξ the actual mask tuple. At an integer input z in [−2184,1911] put t=⌊(z+8)/16⌋, h=⌊(t+8)/16⌋ and f(z)=(t−16h)²+h². For the list of points P in preprice.py the checker verifies, for every successive pair (x,y),(v,w) and every allowed z,

    (f(z)−y)(v−x) ≤ (z²−x)(w−y),     w>y,    v>x.

Thus Qⱼ is at least inverse(k,s) whenever M≥k, by averaging with weights summing to 224s, then taking the maximum. If fewer cells are active the others have input zero. Round D and M upwards to multiples of 50 separately. In each M bin i the lower bound uses k=max(0,50i−49). For D in bin d the nonnegative penalty below can conservatively use max(0,50d−50) as input. Maximizing over both bin indices gives exactly the integer upper bound implemented by price, including downward rounding of subtracted quantities. Thus the unconditional table C satisfies

    C(E+D+M) ≤ B/10⁹ + (a/4) ((D−9632)₊/19040)² + L Qⱼ/10¹².

By convexity of the squared positive part, the average penalty is at most a n²/(4·9520²) on the real RMS event. The quadratic average is ξᵀGξ. Use the chord Gaussian argument in highraw.md at the actual history through the T₂ and O₂ readings. These are computed before the L2 proposal and have no dependence on it. Thus this quadratic exceeds R on conditional mass ≤2⁻¹⁴⁹ before first-passing selection. The indicator of the RMS event is not used in this conditional estimate. Multiplying by 1.01 as in carry/argument.md and adding the unconditional RMS charge, the test implies average C≤39/40 on the remaining paths. The conditional independent L3 search then contributes at most (39/40)^4096. The sum is below 2⁻¹³⁸.

Run preprice.py with l3/tiles.py and highraw.py accessible. For arbitrary nonnegative column weights the same displayed pointwise inequality allows replacing the deterministic energy elsewhere, provided the chosen B and L are measurable at the stated time. For instance individual image energy reveals can be integrated separately by upper envelopes over E. It would be invalid to condition a raw grid comparison on a later observed B or G without preserving those data.
