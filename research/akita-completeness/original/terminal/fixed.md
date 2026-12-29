# Opening and suffix cells for the L2 shape

Use the exact input of [variant.md](../rank/variant.md) and the pre-L2 law in [raw.md](raw.md). Fix j<512. For each of rows 12,13,14,15,29 take the two cells with local indices j and j+512. For odd n and ω=exp(πin/128), let S be the sum of the squared magnitudes of their physical polynomials at ω. Let Q sum the same over the four exponents n+64h for h=0,1,2,3. Let A be the sum of their physical squared norms, before multiplication by 224. The fixed contribution below comprises the four cells of rows 12 and 13. It includes any structural zeros there. The random contribution comprises rows 14,15,29, at most five nonzero cells.

| floor(j/32) | Fixed S | Fixed Q | Fixed A |
|---|---:|---:|---:|
| 0,1,12,…,15 | 409465 | 427886 | 15488 |
| 2,3 | 1117058 | 1127093 | 25152 |
| 4 | 1433330 | 1484231 | 32128 |
| 5,…,11 | 598104 | 616696 | 21632 |

These are deterministic upper bounds. For the random part the following are log moment bounds, using natural logarithms, after the comparisons and exceptions below.

| j | S/8000 | Q/8000 | A/128 |
|---|---:|---:|---:|
| 192,…,223 | 23 | 34 | 214 |
| All others | 11 | 24 | 214 |

Use each column separately, or use Hölder to combine. The entries may be used with a nonnegative multiplier fixed before the corresponding integrations. In particular, at j=240,…,255 and 320,…,327 the argument consumes the setup prefix used in the root compression and thus does not preserve all S₁ row 109 data. A Z₁ bound uniform in that row can be applied first. No such prefix integration is needed at other j.

Keep the external costs of raw.md and its prerequisites. Additionally pay η^(5·128)<1.001 for the final field grids, where η=2³²/q. At j=192,…,223 discard a mask exception of mass <2⁻¹⁹⁰ on the fresh L1 proposal measure. At j=320,…,327 discard an exception <2⁻³⁸⁰⁰ on the indicated comparison law. These charges apply to events bounded by one, before introducing exponential majorants.

## Fixed cells

For raw coefficients x₀,…,x₁₂₇, Stock.pack has physical evaluation

    Σ_{k=0}^{31} ω^μ(k) Σ_{a=0}^3 bₐ x_{4k+a},
    μ(k)=k+48·1{k≥16},    b₀=1, bₐ=2 cos(16aπ n/128) for a>0.

This follows by collecting the two signed entries of each nonsingleton raw coordinate. In particular Σ bₐ²=7. The quartet energy equals four times the sum of the squared magnitudes of the four subsums at k fixed modulo four. The bₐ do not change in this quartet.

Write p=floor(j/32). The four fixed cells are digit planes of individual components of the openings of S₁ rows p,p+16,p+32,p+48. In the ordinary early rows 4,…,33 there is a single root mask, supported on 41 positions of a length-64 vector. Its expansion to degree 2048 uses stride 32, hence only even i in openingEarly. The shift by 15 leaves i even. Call this sparse type s. Rows 36,…,59 use only even i as well, except the extra shifted entry of row 52. Allow all even positions here, type e. Rows 34 and 35 include the special terminal monomials. Allow all positions in them, type d. Rows 0,…,3 and 60,…,64 are zero. The extra scaled term in row 20 is shifted by 16 and has its own digit plane but the same block-0 mask, so both the even and odd indices are confined to the same 41 support slots. Call this type h. Row 52 adds at most 41 odd positions to the full even set, type t. These conclusions concern supports only. They place no distributional assumptions on the shared digit values, including radix ties.

For any real projection direction at p'π/128, use the certified [cosine table](../Roots.lean) of [roots.py](../roots.py). Each projected weight is a single cosine or sum of two cosines. Round its absolute value up by one table unit per cosine. Multiply by eight since the digits have magnitude at most eight. In the sparse case take the largest 41 available projected weights, and in the shared-support case the largest 41 sums of adjacent even and odd weights. Taking all 128 directions modulo sign loses at most the reciprocal of cos(π/128), rounded outwards. For a quartet, do this separately on each residue class. All four classes have identical tables up to phase rotation. Maximize over the allocation of the 41 occupied slots to those classes by the integer convolution in fixed.py. The fixed classes in the table use respectively 2s+e, s+d+e, s+e+h+t and 2s+2e, taking the maximum **after** adding at a common frequency.

For A use the usual single weight at a=0, double elsewhere. For s at most 32 of the 41 slots have weight two. The h slots have weight three or four, at most 32 of weight four. Thus the individual bounds for s,e,d,h,t are 4672,6144,14336,9920,11392. This proves the first table.

## Random cells and setup use

Rows 14,15 intersect at most three actual openings of S₁ rows in [64,110). Row 64 is zero. The other openings have the comparison of raw.md. Every contributing opening here is distinct. The remainder of row 15 comes from the identically zero T₁ outputs 0 through 3. Consequently these rows supply at most three independent radix-16 grid cells.

In row 29 the layout in [StockFold.lean](../StockFold.lean), in local cell units, is as follows.

    [0,192)    T₁ images 108 and 109
    [192,224)  consistency
    [224,352)  actual aQuotient₁
    [352,416)  upper B₁
    [416,432)  upper D₁
    [432,752)  first binary strings
    [752,768)  first compression upper products
    [768,832)  second binary strings
    [832,840)  second compression upper products
    [840,1024) zero.

On the variant comparison the two T₁ images are independent field images, and the actual quotient and upper B₁,D₁ are fresh apart from final forced zeros. The reductions of B₁,D₁ used in binary compression are independent of these upper coefficients by invertible linear changes from full formal products. A binary cell always contributes A≤224 and S,Q≤64·224. Indeed on any physical vector the eight real projection rows for the quartet are mutually orthogonal with squared norm 64. This follows by summing geometric series at the sums and differences of the four angles, or real negacyclic Parseval. A single root uses two of these rows.

For consistency choose the unused S₁ rows among 66,…,108, omitting any that supply one of the three opening cells above. There are at least 40. For all these masks to avoid the last thirteen entries has probability at most

    (binom(115,31)/2⁹⁸)⁴⁰ < 2⁻¹⁹⁰.

This counts colex supports before any conditioning. Otherwise freeze the masks and use a row whose last nonzero coefficient is at least 115. The upper product of that mask with the relevant length-128 opening component is uniform on the first 115 words, independently of the remaining positions, by triangular elimination starting at the highest coefficient. The remaining words can be fixed as translations and the last is zero. Thus allow twelve arbitrary digits in the final thirteen, with the final zero understood. The digit-plane layout uses exactly one component in this cell. The fresh opening used here is independent of the retained Z₁ data by raw.md.

At either compression upper-product interval the paired cell is in aQuotient₁. For the first compression, freeze its binary string and use the fresh setup prefix. For a nonzero string, take a degree-128 input polynomial of maximum degree d among its cells. Its formal product with a fresh setup polynomial has independent uniform upper coefficients at indices 128 through 127+d by triangular elimination, and all higher coefficients of the sum vanish. An all-zero string contributes zero. The same reasoning works at degree 64 for the second compression once its input is fresh independently of the first 4096 setup words used there.

To see this last freshness, only the relevant one of the two first reductions is needed. The first compression reads 32768 or 8192 setup words. Outside the first 4096 words it has a nonzero length-128 binary multiplier except with probability ≤(2¹⁶/q)²⁵⁶<2⁻³⁸⁰⁰. Indeed otherwise at least the high sixteen bits of 256 independent field words all vanish. Every nonzero such binary multiplier is a unit modulo X¹²⁸+1. The two degree-64 factors are X⁶⁴±√−1 by the order of q modulo 256. A pair of coefficients in {0,−1} cannot cancel against √−1 except with both zero. Hence the first reduction is uniform conditional on its binary input and the first 4096 setup words. Translate this independent field value into the second binary string and apply the same upper-product argument. A degree-64 output cell uses two consecutive planes of the same words, independent on the complete grid. No simultaneous freshness of both first reductions is needed.

## Random numerical bounds

After fixing any complementary observations as above, at most five cells use field-to-grid comparisons, with at most 128 field words per cell. Use independent digits −8,…,7 in the grid positions. Zeros may be retained. The centered digit satisfies E exp(tx)≤exp((85/4)t²/2) by its independent balanced binary signs of sizes 1/2,1,2,4. In the evaluation formula the two real projection rows have squared norm 16·7=112 and are orthogonal. The quartet gives eight mutually orthogonal rows of the same norm. Indeed k and k+16 give a quarter turn and the residue classes give the four-point Fourier transform. Deleting input coordinates cannot increase the squared operator norm. The centered subgaussian variance proxy is 112·85/4=2380. The squared norm of the transformed mean vector is ≤112·128/4=3584.

With r=1 or 4 and a deterministic shift of transformed norm at most M, the Gaussian identity for exp(‖x‖²/8000) gives the upper bound

    (1−4760/8000)^(−r) exp(M²/3240).

The consistency exception allows additional shift from the twelve final arbitrary digits. They belong to four k values if counted literally at offsets 115,…,126. The final group has its last coordinate zero. For the quartet the four k values have distinct residues. By Cauchy the additional squared shift is at most 4·7·12·64≤147². The same bound covers the single projection. Use M≤207 there and M≤60 elsewhere. A normal cell costs at most 2.02 or 4.75 in natural logs. In the consistency case there are at most three other normal cells and one binary cell. This gives the two log bounds in the second table.

For A, at parameter 1/128 the full independent-digit charge per cell is less than 42.8 in natural logs by finite summation. Forced zeros only lower this. In the consistency case charge twelve additional units and allow three other normal cells and one binary cell. The resulting total in either case is ≤214. The script checks the elementary exponentials using rational Taylor bounds.

Run `python3 -B fixed.py` beside raw.py, or pass the original directory containing Roots.lean.
