# L3 with deficient, repeated or missing T₂ images

Work on the actual earlier leaf of l3/tiles.md after selecting the original L2 mask and fixing the L2 opening point, before measuring T₂. All ranks below are of the corresponding linear readings on the remaining affine setup kernel. The tests require no independence across groups and no distributional hypothesis on Z₂. They allow the 192 binary cells to be arbitrary functions of the images and earlier data.

On any such leaf satisfying the score bound below, the conditional probability of admission below 1/40 at L3 plus the exhaustion charge on the remaining leaves is **less than 2⁻¹⁴¹**. Thus for an arbitrary fixed input and query one can add the joint probability of reaching the earlier leaf and failing the score test. The latter term is not bounded here.

## Counts and score

Use the Fourier prices of l3/review.md and the packing identity of StockSource.lean. Group the 512 columns into any partition of groups of whole eight-column tiles. Image i occurs in the tile starting at (3312+8i) mod 512. Move fixed images, including all structural zeros, into the known part. For each column j let eⱼ be an upper bound for this fixed energy plus all six Z₂ cells, the opening if present, and 224 for the binary cell if 80≤j<272. At j<240 the opening is the actual L2 opening or can be charged at 14336. These are deterministic upper bounds on the current leaf. In particular no successful rank is conditioned into the distribution of an earlier variable.

Choose a group tilt a>0, the same for all its columns. Each column has a log price Uⱼ in bits, described below. Add to the score

    (142 + Σⱼ Uⱼ) / a

for that group. Sum over all groups and divide by 512. The required score is at most 39/40. The partition, method, tilts, upper bounds, and pivot choices may all depend on the earlier leaf. Empty tiles can instead add just the sum of their known column prices, before the division by 512. If no uncertain groups remain the result is deterministic.

## A convex price and fractional projections

Write C_j for entry j of l3/fourier.txt in units of 10⁻⁹. At integer energy V the table is used at ceil(V/50), with cap 512 beyond the end. Form a sequence D starting with two copies of C₄₀₀ and taking D_j=max(C_j,2D_(j−1)−D_(j−2)) thereafter. Interpolate linearly and extend linearly with the last slope. D is increasing in the weak sense and convex. It gives a majorant D((V+49)/50) for every integer V≥0. The implementation requires all upper arguments used in the truncated moment to remain on the table.

In a tile let n be the number of remaining image polynomials and choose k in 1,…,n. Assume a finite probability mixture of projections is available on the group with the following properties.

* In each tile the chosen projection takes k whole images. Each of its n images is included with marginal k/n.
* All chosen scalar readings together are onto in each member of the mixture.

No random choice enters the prover. This is an averaging identity. For an image count k let X_k be the packed energy of one plane under the grid of k independent full images. It is the sum of 32k independent squares with weight one and 96k with weight two on uniform integers −8,…,7. Choose the smallest c_k for which the probability X_k>c_k is at most 2⁻¹⁷⁴. For every column use

    2^Uⱼ ≥ E[1{X_k≤c_k} · 2^(a D(ceil((eⱼ+49+(n/k)X_k)/50)))].

Indeed each actual image contribution is the mixture average of its contribution when selected and multiplied by n/k. Apply convexity of D before rounding up this last argument. The formula follows after the group comparison below. One can also use mixtures of scalar pivots with the same inclusion probability for each word and the same counts of weight-one and weight-two words in each tile. Then use those counts for the law of X. More generally the inclusion probabilities can differ, replacing each selected square by its value divided by its own inclusion probability, and averaging the resulting log prices with the mixture weights.

For example a pure CRT sign direction for one image allows any one word of each pair at distance 64 to be chosen, simultaneously over the 64 pairs. The free sign component consists of pairs proportional by a fixed nonzero square root of −1 up to sign. The equal mixture of first and second halves therefore covers this image with probability 1/2 for each scalar, using 16 single and 48 double weights. It is enough that the required sign directions exist jointly on the specified projection. There is no assumption that both CRT components are free.

## Cheap covers using different bands

In any tile all original images use distinct bands of the same parity. Indeed the image indices differ by 64 and the band is i mod 10. Suppose any one remaining product in each of any distinct bands is jointly free. For a group of tiles in which the sum of k/n over tiles incident to any one band is at most one, there is a mixture of the required kind. Replace each tile by k copies, each assigning 1/n to its n available bands. Row sums are one and column sums at most one. Pad with dummy rows to make a square doubly stochastic matrix by splitting the remaining column capacities. In its positive support each subset of rows has at least as many neighbors by counting mass. Use a perfect matching, subtract its smallest used weight, renormalize and repeat until exhausted. Each step removes at least one positive entry unless it ends the construction. The resulting mixture of injections has the desired marginal counts. In particular if each tile has at least four available images, eight consecutive tiles can use k=1, since four tiles have each parity. One band may have rank only one over the ordinary ring, even for identical active rows. No within-band independence is needed here.

## Omitted scalar pivots without a coverage hypothesis

If the group has a chosen scalar basis with d omissions in a tile on n remaining images, a different price needs no balancing. Keep the ordinary table C and add the deterministic maximum 64 per omitted single weight and 128 per omitted double weight to eⱼ. Use independent grid digits only at the remaining positions. If only d is known, omit double weights first. This dominates any other placement by coupling, since 128+x²≥64+2x² for every digit x. The variables retained from an actual basis are independent on the comparison grid even when the omitted values depend on all of them. The coupling is applied after passing to that grid. Thus set

    a₁=32n−max(0,d−96n),   a₂=max(0,96n−d),
    e′ⱼ=eⱼ+64(224n−a₁−2a₂).

Take X with a₁ single and a₂ double weights. Use the 2⁻¹⁷⁴ cutoff and the same moment formula with C(ceil((e′ⱼ+X)/50)), without the 49 or n/k. For the cutoff, use the resulting larger coupled sum as the variable defining the exception. One need not assume the missing words themselves are uniform.

## Proof of the score

No mixture needs more than 38401 members. Its vector of inclusion probabilities in at most 38400 dimensions lies in the convex hull of the listed subsets. A longer positive list has an affine dependence, so shift weights preserving the mean until one weight vanishes and iterate. Use this reduction for the balanced case with the same counts and costs per member. In other versions use the stated size limit or verify the actual cutoff union separately.

For each group and projection the complete field grid comparison costs at most ρ=(2³²/(2³²−99))^38400<1.001. Within it the eight planes of every retained word are independent, as are distinct words. The probability of any required cutoff failure is at most ρ·512·38401·2⁻¹⁷⁴. For one projection let Y be the product of its column factors, including the cutoff indicators, calculated on the actual setup values. Thus E Y ≤ ρ·2^(Σ Uⱼ). Within each group take the geometric mean of the Y with the mixture weights. By Hölder its expectation has the same bound, using the averaged log price if needed. On the complement of the cutoff failures this geometric mean is at least 2 to the group tilt times the sum of the actual column charges, by convexity above. This step includes the single-projection omitted-pivot method.

For groups b with tilts a_b put s=1/Σ_b(1/a_b). Combine the group geometric means by Hölder with weights s/a_b. On admission below 1/40 the sum of all column charges is greater than 512·39/40 by l3/review.md. Known-only groups can be subtracted from both sides. The score bound therefore gives a remaining Markov cost at most ρ·2⁻¹⁴². Adding the cutoff union and (39/40)^4096 gives the stated result. This argument is on the original conditional leaf. No grid at a later reading or pair of identically named setup entries has been treated as a separate independent setup.

## Exact checks and numerical comparison

Run fractional.py alongside the original l3 directory. It uses tiles.py and before_point.py including their fixed Fourier table and upper and lower dyadic logarithm checks. The distribution routine uses logarithmic differentiation of the product of the two digit-square polynomials with multiplicities a₁,a₂. The output lists sufficient caps on eⱼ in a homogeneous group, with the tilt used. Some eight-column caps are

    n     k=1     k=2     k=3     k=4     k=5
    1    46750
    2    39850   41100
    3    32550   34800   35650
    4    23750   28200   29550   30250
    5    13300   21000   23350   24350   24900

The 64-column k=1 caps for n=1,…,5 are 48100,42550,36950,31250,25500 respectively, using group tilts chosen separately. For a heterogeneous group use one common tilt and the summed log prices.

The 96 recorded earlier energy lists in first.csv and second.csv provide a scale check. All 96 meet the score bound with 53 arbitrary omitted scalars per tile, maximum score below .967. At 54 omissions, 93 pass. Under a balanced k=n−2 cover in each tile all 96 pass below .700. Under a balanced k=1 cover across each group of eight tiles they pass below .489. These figures test the prices under stated rank and coverage hypotheses. They establish neither the hypotheses in the recordings nor any distribution of earlier energy lists.
