# Image energies via fractional projections

This is a replacement for the omitted-word correction in images.md when many dependencies involve duplicated or distributed information. It applies to any fixed request under the same first-passing and shared-setup observation order. It gives no automatic rank or range conclusion.

At a pre-image leaf, separate deterministic scalar readings including structural zeros, and charge their actual known energies H₀ to the remaining source. On the variable field words i choose a probability mixture of sets J of simultaneously free scalar readings. This means the selected output linear forms are independent on the remaining setup kernel, so the selected values are uniform and independent. Let pᵢ>0 be the total weight of sets containing i. For instance, if there are d identical copies of each member of a free list, choose one copy of each uniformly. The same applies to copies up to nonzero scalings and fixed translations. More generally a cover need not assign equal probabilities.

Let T denote the energy of the variable words only. At any s>0 the conditional moment satisfies

    E exp(sT) ≤ ∏ᵢ [η F(s wᵢ/pᵢ)]^pᵢ,

with wᵢ,F and η from images.md. Indeed for each set J take the exponential at s of the sum of wᵢ Dᵢ/pᵢ over its elements. Their mixture-weighted geometric mean is exactly exp(sT). Apply Hölder and then the full representative-grid comparison only on each chosen set. The full-grid upper comparison uses the independent digit squares described in images.md. There is no claim of joint independence of different sets. The same inequality can be used in later calculations on a fixed leaf without paying another exceptional mass. All quantities in the comparison must be chosen before observing the variable readings.

For uniform prices let p≤min pᵢ. First remove the common factor η^(Σpᵢ) ≤ η^(128N) using η≥1. By convexity of log F with log F(0)=0, each remaining factor F(s wᵢ/pᵢ)^pᵢ is increasing when pᵢ decreases. In these factors alone bound all pᵢ by p and fill any missing terms at the usual number N of polynomials with factors at least one. With conditional probability at least 1−2⁻¹³⁸, T is below the corresponding image limit. The remaining amount is for the actual response, opening, binary terms if present, and H₀. Structural zeros cost nothing. Nonzero deterministic words can instead be charged just by their excess over the mean grid energy wᵢm since each fictitious factor F(swᵢ/p)^p is at least exp(swᵢm).

    p      L4 images   L4 remaining   L5 or T images    L5 remaining    T remaining
    1       11587041       13446062        22894820        24114320        13729385
    7/8     11623382       13409721        22996272        24012868        13627933
    3/4     11668504       13364599        23122197        23886943        13502008
    2/3     11705434       13327669        23225337        23783803        13398868
    1/2     11805463       13227640        23504873        23504267        13119332
    1/3     11973724       13059379        23975412        23033728        12648793
    1/4     12115955       12917148        24373817        22635323        12250388
    1/8     12558204       12474899        25612094        21397046        11012111

Run late.py alongside original/grid.py. Floats only propose candidate tilts and ceilings. The exact inequalities use the upper arithmetic of grid.py and a lower Taylor polynomial raised by downward-rounded products. For ceiling H the check is

    F(s/p)^(32N) F(2s/p)^(96N) < exp((sH−96)/p),
    η^(128N) exp(−96) < 2⁻¹³⁸.

For a fixed p these bounds also control the joint event of reaching the indicated observation with a valid cover and losing the energy test despite meeting the remaining allowance. If p is selected on each leaf in the table, the same joint bound holds by conditioning. Whenever the net loss correlations with later variables are not known, the remaining allowance must be checked as a joint event. The image bound itself does not price reaching that event.

For comparison, if all words form identical pairs, each pair being independent of the other pairs, full rank is lost on half of the readings. The arbitrary omission bound of images.md would allow an excess of 1025.5 times 10752 at L4. The p=1/2 estimate costs an extra 218422 over the full image ceiling. No hypothesis on which packed coordinates are doubled is needed for the latter.
