# Keeping a single L2 column pair through the earlier comparison

> **Column layout review.** The L3 inference using all three planes of one response pair in one column is withdrawn. [The address calculation](../columns.md) gives the corrected placement. The individual pair estimates and setup rank calculations can still be used with their own hypotheses.

Use the eleven donors of ../rank/variant.md with its zero query and fixed family. This note replaces the shape test by expectations of functions of **one** pair of columns under the earlier comparison grids. The earlier rank cost is included. The protocol never tests these functions. In particular the original selection law, shared setup and L2 input cells are unchanged. The claim is a written implication for Stock.Coins. Verifying the remaining expectations is a separate problem.

Run weighted.py beside basis.py with assertions enabled. It relies on basis.md, first.md, early.md and the L3 estimates in earlier.md, shift.md and ../l3/shape.md.

## The comparison expectation

Use the comparison law below, writing E* for its normalized expectation.

1. Use the original root proposal and root data. Keep the initial 32 large setup entries. Use independent uniform field readings for the nontrivial high quotient at the root and the formal B₀ products as specified in ../rank/donor.md. More precisely, B₀ consists of eight independent formal products each of 511 coefficients, and D₀ is zero. Use independent centered 32-bit grids for the T₀ words as in first.md. This gives all S₁, including its auxiliary suffix.
2. Take the actual uniform first opening point and a single fresh L1 proposal. Use integer balanced digits of the response as in first.md, including on the extension to proposals that fail. Form all opening digits as usual. The first L1 proposal here means a fresh prospective draw, without conditioning on passage.
3. Conditional on these data, set T₁ indices 0–3 and 60–64 to zero. Use independent complete radix-16 grids for the other T₁ words and independent uniform field readings for D₁, B₁ and the actual aQuotient at L1. The former two are one and four full formal products of length 511 each. The quotient has 2047 free coordinates. In all formal readings the unused final coordinate is zero. Use the actual binary maps with the retained setup prefix. Use the actual consistency quotient except as bounded below. Replace all eleven donor blocks by their logical digit means before packing.

These comparisons follow by first applying the projection bound on the actual pre-T₂ observations for each group of 32 columns. Apply the L2 selected-mask comparison at fixed S₂. Then use the family and donor arguments, which give joint freshness of **all** 101 nonzero T₁ indices together with D₁ and the high product. Translate this last product to the quotient before exposing T₁ digits. The corrected formal B₁ is jointly free on good leaves. An independent auxiliary B₁ can therefore be substituted before dropping its indicator. Use the L1 selected-mask comparison and the initial root comparison, also translating the high reading to the quotient. The density prices are at most 1.01 each for the two mask selections, 1.01 each for the T₂ and T₁ grids and 1.05 for the T₀ grid. The last inequality follows by truncating the binomial expansion of (1−99/2³²)^(2048·1024) after the negative cubic term. The terms decrease in magnitude. These are bounds on expectations of nonnegative majorants after paying for exceptional histories. They give no conditional freshness on an event selected using that majorant.

## Sufficient prices on the earlier grids

For j=0,…,511 use Gⱼ of ../l3/shape.md formed with the mean donors. Take any positive bounds Tⱼ≥tr Gⱼ, Λⱼ≥‖Gⱼ‖ and Rⱼ≥tr(Gⱼ²)/Λⱼ. In particular one can always take Rⱼ=Tⱼ and Tⱼ≤123 million by the cell bound below. Use bounds depending just on the 60 cells at j+512ℓ, with the consistency exception below, and on auxiliary data fixed by the specified variation. No L2 point or mask may be used. Write

    D=N²/.2625,
    S(N,T,Λ,R) = [D−T−R log(1+(D−T)/R)]/(2Λ log 2).

Use S=0 for D≤T. Logs inside this formula are natural. For N>0 this gives a per-pair prospective-mask upper bound 2^-S for the probability of the weighted norm exceeding N. Indeed take the Gaussian determinant estimate in ../l3/shape.md with Y=Λ/x. Bound the determinant log by xT/Λ plus (−log(1−x)−x)R/Λ using the series above degree one. Set x=(D−T)/(D−T+R). Markov gives the stated result. It holds at each fixed S₂ and therefore also under the comparison law.

Use the following bins for the **maximum** weighted fixed-part norm over the 512 paired columns. The first bin includes zero. Each subsequent bin excludes its lower endpoint. The prices m are rounded down.

    lower N    upper norm    tilt      m
         0        9000       61/8    153
      9000        9500       61/8    146
      9500       10000       61/8    138
     10000       10500          7    130
     10500       11000          7    123
     11000       11500          7    114
     11500       12000          7    103
     12000       12500          6     94
     12500       13000          6     87
     13000       13500          6     79
     13500       14000          5     65
     14000       14500          5     58
     14500       15000          5     50
     15000       15500          5     41
     15500       16000          4     30
     16000       16500          4     22
     16500       17000          4     14
     17000           ∞          —      0

A sufficient hypothesis for joint L3 exhaustion **below 2^-145** on this family is that for each row with N>0,

    (1/512) Σⱼ E* 2^(−S(N,Tⱼ,Λⱼ,Rⱼ)) ≤ 2^(m−160).

The last row pays for overflow directly. All other rows use the basis.md calculation at the indicated upper norm and tilt, with t=.57. The checker expands the domain of the cached kernel only, to cover the longer high-plane tails. The original spline and all arithmetic inequalities remain unchanged.

## Preserving the pair when integrating the first ten openings

For each j choose its own variation in first.md. In the ten S₂ response rows, omit every complete triple whose source column c belongs to

    { floor((j+512ℓ)/48) : 0≤ℓ<24 }.

The remaining complete triples still have distinct sources. Each quarter loses at most one column. Of opposite quarters (0,3) and (1,2), one loses none, since the relevant cells occupy quarters of the same parity. The checker verifies at least three triples in each quarter, with at least four and both values of every start bit on one side of each opposite pair. For each retained c choose a T₀ digit cell as in first.md but take the first b in 66,…,108 with 256b+c−16768 divisible by eleven **outside**

    { floor((j+512ℓ)/32) : 0≤j+512ℓ<3520 }.

The exclusions are all in one residue class modulo sixteen. There is at most one per congruence class modulo eleven in the candidate range. Thus all O₁ cells entering pair j stay fixed, as do all its 24 Z₁ cells. The four unchanged rows of basis.md remain unchanged, since all b exceed 63. T₁ and the auxiliary suffix are fixed except for the consistency quotient. Its only possible hits in the target pair are one cell of row 29 for 192≤j<224. The exact consistency quotient may be used everywhere in the actual comparison. For the **shape upper bound** use a deterministic bound on this one cell, so the weight does not depend on it.

Use the proof of first.md with the potentially shortened quarter as f and the unshortened quarter as g. The zero-polynomial bound becomes Z=A·8^(−3·3·16) and the two-zero bound becomes Z². The divisibility test for a specified factor of f only needs the properties of g, so its cost remains R=A·8^(−48). All top and paired-projection calculations apply unchanged. The union over 512 choices of j, ten rows, 64 projections and two opposite sums at divergence threshold 2^-12 costs <2^-149 on the initial grid. Remove this joint exception once. In the individual weighted calculation retain just the good indicator specific to j. The good indicator for the first bin may be taken from the j=0 construction.

## Why the full price multiplies

Choose the bin on the actual history before exposing T₂. The earlier high-frequency, cutoff and mask exceptions are shared. The low-plus-high estimate uses a common tail event by evaluating the last high-plane cutoff at the actual assigned bin. The cutoff has the stated marginal bound at fixed prospective masks and non-donors for that bin, so it is paid once. The cutoffs at protected openings do not depend on the chosen tilt. Use the same endpoint comparison and unexposed paired columns as in early.md, including its two successive Cauchy steps.

The bin depends only on the prospective L2 masks and non-donors, and remains fixed under all donor variations. The resulting product of opening prices P₅P₄ has no mask dependence. Thus the first bin can simply drop its indicator. For any subsequent bin retain the implication that some j has fixed-part norm greater than N. Sum over j and integrate the fresh masks at fixed non-donors. This inserts the factor

    wⱼ = 2^(−S(N,Tⱼ,Λⱼ,Rⱼ)).

Equivalently take the sum over j before the first ten opening calculation, retaining the matching good indicator for each summand. No independence between the 512 tests is used. The overflow bin needs only this same per-j bound.

In each summand use the generalized Hölder argument of basis.md with **measure wⱼ times the comparison measure**. It need not be normalized. For each of the first four factors the varying T₀ groups above leave wⱼ fixed. The conditional P₅ bound on the good set is therefore unchanged. The associated Aᵣ stays fixed throughout the variation. Remove the good indicator after that integration and average Aᵣ at the fresh L2 point using the uniform row price of basis.md. In each other factor remove the good indicator immediately and apply the uniform row price at all fixed inputs. Since wⱼ is independent of that point, each factor now contains E* wⱼ inside its power. The powers sum to one. Thus the full E* wⱼ multiplies the Markov price 2^-m. This conclusion still holds if wⱼ is replaced by a nonnegative majorant using any data preserved by the j-specific variation. In particular the formula retains joint dependence among the response cells, the opening cells and the earlier images.

Summing over j gives at most 2^-151 per positive lower endpoint under the sufficient hypothesis. The first bin costs at most 2^-153. Using 2^-151 for all eighteen bins, the budget in weighted.py is below .711·2^-145, including the rank price 2^-148 of ../rank/variant.md, the endpoint, T₀, mask, cutoff and frequency costs from first.md and basis.md, and the original retry price. The comparison factors are included once for each summand. No additional exceptional probabilities have been assigned to the matrix tests themselves.

## Computing or bounding a per-pair weight

For the 60 physical inputs X at j+512ℓ the trace is 224 Σ‖X‖². A non-donor packed cell has squared norm at most 14336. A packed mean has squared norm 56. This gives the deterministic bound 122304000. For each odd root θ put d(θ)=Σ |X(θ)|². The Fourier calculation of ../l3/shape.md gives Λ=2 max d(θ) as a sufficient operator bound. One can split the sum into Z₁, O₁, T₁, mean and suffix contributions, use joint bounds on the sums, or retain the two-dimensional Gram matrices and weighted compression of ../l3/shape.md. A single unknown real cell of squared norm e adds at most 64e to d(θ) by conjugacy and Parseval. For the one possible consistency cell this gives 917504. When using the matrix bound with that cell, one can always replace its entire two-cell block contribution by the sum of its two squared evaluation bounds times the identity. All energy and evaluation bounds must hold for every variation used in the weighted calculation.

For a disjoint partition into classes at one j with probabilities pᵢ and upper bounds Tᵢ, Λᵢ, Rᵢ use Σ pᵢ 2^(−Sᵢ). One may first bound the Z₁ terms and then the other terms conditional on those data. A product of class probabilities is valid only with a sufficient conditional bound. No independence between Z₁ and O₁ is assumed. For thresholds in the tail, sums of differences of successive increasing prices times the corresponding tail probabilities give the same upper bound without requiring disjoint events.

In millions, the following sufficient operator caps give the per-pair target on every bin. The last two columns require the stated stronger bound on the squared trace statistic tr(G²)/Λ. R=T is always available.

    T        R=T      R=T/4     R=10
    35       4.21      4.61      4.59
    40       4.10      4.57      4.57
    45       3.99      4.52      4.55
    50       3.89      4.48      4.52
    60       3.70      4.38      4.48
    70       3.52      4.26      4.42
    80       3.35      4.13      4.35
    90       3.19      4.01      4.27
   100       3.04      3.90      4.20
   110       2.86      3.78      4.12
   123       2.62      3.64      4.02

For larger Λ the following table rounds max(0,max_bins(160−m−S)) upwards in bits, ignoring the first bin and taking R=T. It is the excess charge **for a single stratum**. When adding many strata, use their weighted sum per bin. A zero in the table can hide useful slack, so the explicit S formula is preferable when integrating.

    T \\ Λ    3   4   5   6   7   8   9  10  11  12  13  14
     50      0   3  31  53  68  80  89  96 102 107 111 114
     60      0   8  36  56  71  82  91  98 104 108 112 116
     70      0  12  40  60  74  85  93 100 106 110 114 117
     80      0  16  43  63  77  87  95 102 107 112 115 119
     90      0  20  47  66  80  90  98 104 109 113 117 120
    100      0  23  51  69  82  92 100 106 111 115 118 121
    110      4  27  54  72  84  94 101 107 112 116 120 122
    120      8  32  57  75  87  96 103 109 114 118 121 124
    123      9  33  58  75  88  97 104 109 114 118 121 124

The script's saved function uses ordinary units. It bounds log 2 by .693148 using a positive Taylor sum, then reduces the logarithm argument to [1,2) and uses the atanh expansion through degree 17 with a geometric remainder.
