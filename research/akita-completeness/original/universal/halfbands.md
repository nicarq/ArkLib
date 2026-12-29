# A comparison on every band using double differences

Take [the original fresh law](outputlaw.md), any fixed request and query, and the actual eight response rows r=0,…,5,10,11 of X₂. The tests below apply separately to each row and band, with no assumption on the root proposal. They concern the original shared setup.

**Which hypothesis is eliminated?** At a position passing the calculation below, neither its image energy nor surjectivity of its product on a fiber preserving the response is needed in the pre-L2 test. One can charge both halves from the independent digit histograms, without requiring either half to be independent of the other. All ten positions in each of the eight rows qualify if the native packets touching the selected stripes have full row rank on both large factors modulo all other packets touching C. This sufficient condition requires a rank increment of 112 on a given row and no restriction to exterior setup columns. There are weaker tests below including some deficient cases. These tests are not automatic at every request.

## Result and conventions

Fix the root proposal and the prospective L1 masks. Use the 22 columns C of [sevenbands](sevenbands.md) that feed the response row and F the columns entirely represented with all three planes. The setup is still independent and uniform here. Use the event I that every logical L1 response coordinate on C passes the L1 interval. It suffices to keep this indicator and drop all other success indicators for a nonnegative test of one product. In particular no multiplier for the first accepted L1 mask is needed in this fresh estimate.

For either consecutive half of 64 field words of the T₂ product in the specified band, let ν be its law weighted by I, and write α=E I. The conclusion is

    TV(ν, α·uniform) ≤ 2⁻¹⁷⁰,

with TV half the sum of absolute differences. When all 21,504 words below are available and the dimension cost is 1968, one gets 2⁻²⁰⁵. This result is a marginal estimate, even across different bands of the same row.

## Selecting raw digits

Let B consist of the first four and last four columns of F, taking on each column all 512 logical sites i divisible by four and all three planes at those sites. A consists of the other logical digits entering this row.

Under [Stock.response](../StockSource.lean), the expansion of each L1 mask has stride 16. All source sites for B therefore have the same residue zero modulo four. The raw rows supplying the native digits in C, and all other fixed contributions, are exactly those of sevenbands. Each native product occupies 88 consecutive chunks, each chunk being one radix-eight digit on 256 words. Each of the eight groups of eleven chunks in that product uses its own consecutive set of 256 words. In B there are 336 touched groups, on each of which 64 distinct word positions contribute. Write T for those 21,504 underlying field readings. Raw digits elsewhere in those same words may determine part of A.

Take any sublist X of T which is jointly uniform and independent of all remaining native readings used on C. This is the rank increment test for X after removing it from the list of distinct words. It is always legitimate to take fewer such words. For each omitted word count ℓ−1, with ℓ the number of its digits used in B. Denote the sum by c. No penalty is necessary for a one-digit contribution.

## The dimension test

For a nonzero prime-field character of the chosen half, extend its coefficient vector by zero to the whole product, obtaining λ in the degree-128 ring. Use the ordinary coefficient pairing. The map taking a packed multiplier to the setup dual multiplies its involute by λ, independently on each small setup cell in this band. Indeed the coefficient dot product is the constant term against the involute. Equivalently express the character phase as

    ⟨H_A U, a(U)⟩ + ⟨H_B U, b(U)⟩,

where U is the setup and a,b are the logical digits on A,B. Here H_B* on a B array first inserts just these logical entries in the row, packs them, and takes the preceding dual map. The selected entries are exactly the singletons in pack. They occupy [0,16) and [64,80) within each of 384 small cells, sixteen in each of 24 big slots.

Every nonzero λ here is a unit. The two degree-64 factors are separated by writing the polynomial in its two halves and evaluating X⁶⁴ at ±√(−1). Exactly one half of λ can be nonzero, of degree at most 63 after removing the factor X⁶⁴. Thus H_B* is injective.

Put D=ker T. One may use for d any bound, uniform over such λ, on

    dim( image H_B* ∩ image T* ).

For example one can just count the dimension of the part of image T* supported on the 24 selected setup slots of this band, by subtracting the rank on the other slots from the whole rank. The following is a second bound independent of the band.

Write Φ for the pullback from complete native packet readings to setup duals. It commutes with simultaneous negacyclic shift G on the big slots because the adjoints are multiplications by the involuted native cells. Put P for the coordinate space of T in the full packet list, so image T*=Φ(P). Define δ to be the rank deficit of Φ on the sum of the following eight translates of P,

    G^(1024u+t) P,    0≤u<2,   0≤t<4.

These supports are disjoint. In a packet the touched groups are at most four consecutive groups. Indeed an interval of four columns uses 32 chunks, and the two intervals are too far apart to enter the same packet, as checked by [halfbands.py](halfbands.py). The 1024 shift changes the group by four, while t moves the residue zero to t within each group. In particular δ is the deficit of an explicit list of 172,032 scalar readings. If Φ is injective on the complete touched packets then δ=0.

Let V be image H_B*. It is invariant under G^1024, since this only permutes entire small cells, possibly changing signs, within each selected big slot. The sum of V,GV,G²V,G³V has dimension at most 41·384. To see this first shift inside each small cell by t. After factoring out the common λ the four translates of the involuted singleton supports occupy at most 2·19=38 positions. A big shift in place of these small shifts can only change the first three coordinates per cell. It makes no difference which direction the involution took on the original coordinates. Now take a section of V∩Φ(P) back into P and translate that section eight ways. The images of the translates span dimension at most 41·384, and their domain is a direct sum. This proves

    d = floor((41·384+δ)/8) = 1968 + floor(δ/8)

is sufficient. The bound does not require that the unselected raw readings be jointly independent.

## The projection after the two squares

Use the two Cauchy–Schwarz steps of [rankcarry](rankcarry.md), translating the two pairs simultaneously by d₀ in D. For precision when some words of T were omitted, put those words among the held readings Y. They stay fixed under d₀, as do the redrawn words. Each term of the B phase is linear in the setup at a fixed B multiplier. On the four corners the increment of the alternating phase under d₀ is therefore

    ⟨H_B d₀, b(U+e)−b(U)−b(U′+e)+b(U′)⟩.

The simultaneous translation preserves the averaged law. On averaging over all d₀ the term vanishes by character orthogonality unless the alternating B vector belongs to the kernel of (H_B|D)*. This kernel has dimension at most d, since the annihilator of D is image T* and H_B* is injective. The B passage indicators are preserved, so one can recompose on each site with coefficients 1,16,256 over the prime field. The linear image of the kernel under this recomposition still has dimension at most d.

Thus a fixed prime-field projection of rank at least 4096−d must annihilate the alternating integer response on the 4096 sites. Choose this projection before any random words are drawn. In particular it does not depend on the held readings or on the shift e.

The 44 raw rows give the nonnegative characteristic factors in rankcarry. Any omitted words give zero alternating differences. On restricting an individual raw row to the subspaces there, a word with ℓ sites normally costs one rank. An omitted word costs ℓ, hence an additional ℓ−1. Rank losses can be subtracted even when the resulting lower bound in a given row is negative. Hölder gives the following bound on a coefficient of the I-weighted measure at every nonzero λ,

    |ν̂(λ)|⁴ ≤ 2^(−h),    h=3 (4096−d−(64·336+c)/44).

This uses the characteristic convention ν̂(λ)=∑ᵧν(y)χ(λ·y). By Parseval and Cauchy–Schwarz the variation in the statement is at most

    ½ √(∑_{λ≠0}|ν̂(λ)|²) ≤ ½ · 2^(1024−h/4).

In particular use h≥4776, which holds when

    44(d−1968)+c ≤ 2080.

This permits δ up to 383 if all readings are available. At δ=0 it permits discarding all 64 words in three whole groups, even at the maximum length of eleven. A dropped word must be put on the held side when checking the independence of the remaining list. These are tests on the actual fixed input. They never require a new setup, nonce, offset or transmitted value.

## Energy consequence

For each qualified image use its two halves separately as in [vectorprice](vectorprice.md). All 255 subset tests and the one vector test of each half can be combined into **one event before applying TV**. The grid and cutoff cost per half is therefore at most

    2⁻¹⁷⁰ + 256 η⁶⁴·2⁻¹⁶⁶.

There are at most 160 halves, costing below .00004 in units of 2⁻¹³⁶. On the complement, use the HALF and vector budgets for any such position that is not already charged as a primary or secondary. Selecting positions after the comparisons is legitimate because they pass simultaneously. They need not be independent. This removes a corresponding energy from the residual but increases the price of the tile. As in vectorprice a test retaining a value can be used as an alternative. The union allowance for E there remains .005 by [halfbands.py](halfbands.py). There is still no proof of the joint residual tail at every request. See [the unrestricted target](../unrestricted.md).
