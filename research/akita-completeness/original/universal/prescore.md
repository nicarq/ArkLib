# Four columns with 126 images removed before proposing masks

Use [highcharge](highcharge.md) on the original fresh law. Fix the input, ordinary query, passing root proposal and independent L1 point before setup. Average over the latter two with their original weights. No source count, rank, or occupancy hypothesis is needed. The price below depends on X₂. Its real distribution is open.

Use r=1.00435, the 25 classes of [bandclasses](bandclasses.md), the 126 products of [prefixweighted](prefixweighted.md), the binary allowance, structural flag σ and rotation prices of highcharge. Keep that note's nⱼ, Iⱼ and dⱼ. Write Lⱼ,Mⱼ,Hⱼ for the low, middle and high pair energies at their [physical addresses](../columns.md). Set

    Yⱼ = Lⱼ+Mⱼ+Hⱼ−9632−2·5170,
    Rⱼ = Vⱼ−Lⱼ−Mⱼ−Hⱼ−Iⱼ−(nⱼ−4−dⱼ)5170.

R reads only the 174 remaining products, opening and binary allowance. The fresh [endpoint](../EndpointLaw.lean) can be sampled before the L2 masks. Take a nonempty subset A of k≤4 columns of one class and N=A or N=A+i with one i∈A repeated. Count multiplicity throughout. At fixed X₂ take

    B(N) = log_r E_ξ [1{L2 pass} r^(∑_{j∈N} Yⱼ)].

Use minus infinity for zero mass. The law is exactly the 30 prospective independent rows of [Stock.masks](../StockSampler.lean) at level 2. This number uses no realized response or image. Any upper bound suffices. In particular the range test can be kept only at the selected cells. This can be expensive.

Alternatively, add Mⱼ−2·5170 to Rⱼ and subtract it from Yⱼ. The resulting statistic reads the actual middle digits. The two estimates are alternatives.

## Covered image charges

Use two lists on the products touched by A. A product appears at most once on each list even if used in several columns. Call a product split if on just one list and shared if on both.

* With no late row (23 through 28), share all openings and all early raw products (rows 16 through 22) sole in their band among raw products. For a band with two early raw products put one on each list.
* Otherwise put all early raw and opening products on the first list. On the second put the late products, exterior openings, and exterior early raw products on bands without any selected late product. Exterior means bands 4 through 9. If the second list already contains every product, use it twice.

Charge an occurrence of a plane at a given column according to the multiplicity m of that column in N. Sum with multiplicity to obtain P(N).

| | m=1 | m=2 |
|---|---:|---:|
| Shared | 0 | 376 |
| Split | 376 | 1165 |

A designated structural zero (σⱼ=1) costs zero. Any additional structural zero can use −5170. Use only zeros known by these comparisons before setup.

On the common submeasure of [heldbands](heldbands.md) and [mixedsix](mixedsix.md),

    ∫ r^[∑_{j∈N}(Iⱼ−(dⱼ−σⱼ)5170)−P(N)] ≤ 1.                          (1)

Indeed the geometry in bandclasses and prefixweighted allows at most one opening per band. With a late row present there is only one such row and at most one early raw per band. Otherwise there are at most two early raw per band. Each list without a late row uses heldbands with no F, so the prefix openings are independent on their original marginal by disjoint setup bands. The other lists use mixedsix. Apply Cauchy on the common measure, doubling exponents only for split planes on the list that uses them. For a packed independent digit plane W the bounds on (ρ¹²⁸ E r^(aW))^(1/a) r^(−5170), ρ=2³²/(2³²−99), are 1, r³⁷⁶, r¹¹⁶⁵ respectively at a=1,2,4. Different planes in one product are independent on that grid and the density per plane covers every product used. This proves (1) without joint independence of the lists or any observed X₂ restriction.

## Weighted estimate

Put

    T(N)=B(N)+P(N)+∑_{j∈N}Rⱼ,
    lᵢ=c(nᵢ,σᵢ)+3000−9632−(nᵢ−2−σᵢ)5170−1300,

using c of highcharge. Thus lᵢ≥16631. Let D be the maximum of zero and the following expressions over the indicated A,i,

    T(A)−k hₖ,    T(A+i)−k hₖ−lᵢ.

In units of 2⁻¹³⁶ these bounds on E_fresh [1_S 1{p₃<1/40} r^(−D)] include all common exclusions.

| h | Bound |
|---|---:|
| 5000, 3750, 3400, 3300 | .284 |
| 4720, 3600, 3300, 3200 | .074 |
| 4200, 3200, 3000, 2900 | .0048 |

Use (3) of highcharge multiplied by r^(−D) on the bad event outside the angular exception. Expand by the active sublist A, dropping activity indicators on nonnegative terms. For N=A the price exponents are

    ∑_{j∈A}(Vⱼ−Nⱼ)=∑_{j∈A}(Yⱼ+Rⱼ+Iⱼ−(dⱼ−σⱼ)5170−1024).

For N=A+i add Vᵢ−c(nᵢ,σᵢ)−3000. This adds the same summand before subtracting 1024, less lᵢ+1300. By D the resulting exponent after discount is at most

    k(hₖ−1024)+∑_{j∈N}(Iⱼ−(dⱼ−σⱼ)5170)−P(N)
       + ∑_{j∈N}Yⱼ−B(N)−1300·1{N≠A}.

Histories with zero passage need no test. At fixed earlier data take the prospective expectation retaining L2 passage. The response term costs at most one, even with repeated columns. In the middle-only variant this inequality was applied pointwise before averaging. Drop earlier passage indicators and use (1). The remaining coefficient calculation is prefixweighted.py with Z replaced by one, the multiplier w_g/.78 of highcharge, and factor 1+4r⁻¹³⁰⁰ covering all extra terms. This also covers the all-inactive term. Common losses are .00049 · 2⁻¹³⁶ + 2⁻¹⁴⁹⁰ + 2⁻¹⁴⁷. There are no low, high or image caps.

Run [prescore.py](prescore.py) after highcharge with its dependencies. Under independent uniform low and middle digits the four such planes cost at most 708 per column after centering, or 2212 per occurrence in a doubled column. This does not compare the actual law with the reference.

For example on the first line a sufficient remaining estimate for [Stock.fresh_exceptional](../DrawLaw.lean) is

    Pr_fresh[S, p₃<1/40, D>0] ≤ .708 · 2⁻¹³⁶.

It suffices to bound the smaller integral of 1−r^(−D) on this event. The fully pre-mask version also allows bounding the D>0 probability before L2 passage. These estimates remain open.
