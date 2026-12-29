# Seven joint comparisons covering sixty high donor products

Use the prospective law with the same exterior B₀ substitution as [highkey.md](highkey.md) and the two independent B₂ replacement fields. Use a single extension of the L1 response for all comparisons. For all response contributions to X₂ use the balanced low digit of the integer response, leaving both other planes as in the prospective calculation. Compute all subsequent readings consistently with this extension. On actual L1 passage this is exactly the original process. Use the first-passing density bounds and remove the pass indicators before the comparison.

The following seven **separate** sets J each admit one independently uniform high Y product per eight consecutive columns through all other X₃ cells on J. Keep all ten setup bands, the proposals and points. D₂ is also held on the two J that read it. In the other comparisons no retention of D₂ is required. The summed variation of the seven prospective marginals from their actual retained marginals times independent donor fields is below 2⁻¹⁹⁵. There is no product-independence assertion across different J.

    [0,64)        [64,144)       [144,176)      [176,208) ∪ [240,272)
    [272,352)     [352,464)      [464,512)

Use the layout in [joints.py](joints.py), with anchors and rank hypotheses below. For each eight-column tile starting at j it prints j, the donor row in X₃ and the input pair (r,b) for Y(r,b). All tests are sufficient and allow the unit example of hashM.md.

## Requirements for a general J

Write C for the X₂ columns read in forming the six X₃ response rows on J. If J meets [144,208) or [240,272), keep all X₂ openings. Otherwise keep just the openings in X₃ row 6 at j in J below 240. This covers the required bits of both branches since the B₂ replacements and setup bands are retained. Write I for the indices of kept openings. Keep every T₂ product occurring on J other than the donors being released.

For the high products from rows 27 and 28 use the corresponding hypothesis and visible-cell budget of [rankloss.md](rankloss.md) with all of C required. These comparisons retain the entire Z₁ and so also retain its common extended digit version. For any other donor on J, use the two packet and setup tests in highkey.md separately for that donor with these refinements.

* Choose L wholly inside r, but now allow its 48-cell blocks to meet C. Let w count the ordinary cells of these blocks meeting C. Choose F avoiding C and every row supplying a T₂ product on J. Require 8|F|−2t≥198 where t is the largest number of top columns among the F columns for a fixed pivot coordinate.
* Let n count the indices in I of rows meeting L or F. Let B be the set of other bands d for which Y(r,d) occurs on J, including other donors. In the second rank test for S of highkey.md additionally include all big slots s+64(d−b)+i for s∈S, d∈B and i=0,1,2. These are distinct from S by alignment and band separation.
* For L charge three bits per lower letter and two per top, subtracting 86 per column, to obtain k. Require

      k − 512w − 32(512+128n+128|B|) − 4096 ≥ 3000.

The checker uses a=96. The required native positions for its first rank test exceed 639, and the second rank test for the unit layout follows from the same column exclusions as in highkey.md. Run the rankloss checker separately for rows 27 and 28.

## Improved entropy price

Use the variables v,e,H of highkey.md. At each initial observation let p(v,h) denote the joint probability mass of the selected L letters and hash value H=h. Exactly as there,

    E Σ_{v,h} p(v,h)² ≤ 4·2^−k q⁻⁴⁰⁹⁵.

For the full-grid count the same chosen pivots per F column include at most t top columns for each pivot index. Thus every nonzero dual of Hankel rank r' costs at least 66r' bits on F, as required for the same geometric sum. On L all 8·256 letters in the column are prescribed. A raw word with low pivots and no top pivot incurs at most a 5/4 loss on the three-bit price. In any such column only the **last** touched group of 256 words can lack its top among the prescribed letters. The loss for these is at most (5/4)²⁵⁶ < 2⁸⁶. This also works for words spanning columns in L and F, since any additional F pivot either carries its own lower price or makes the top prescribed.

Here it pays to discard small mass before counting all additional labels. Drop H atoms of conditional mass below 2⁻⁵⁰⁰ q⁻⁴⁰⁹⁵ at cost at most 2⁻⁵⁰⁰. On the remaining observations the averaged conditional collision mass of v is at most 4·2^(500−k), by the preceding joint bound divided by this threshold. Next drop conditional v atoms larger than 2^(1000−k), at cost at most 4·2⁻⁵⁰⁰. Both tests are made before observing the additional labels and are independent of the high key after translating H to its variable part. They depend only on the packet law at e and the translated hash with P and the anchor mask.

Now retain the following labels, always as contributions before fixed offsets are added.

* Keep the same O₁ contribution and the affected O₂ contributions for the n kept rows.
* Keep the raw digits of the w visible cells on L at 512 bits each.
* For each d∈B keep the contribution on L to Y(r,d), 128 field words each.

Their combined cost is l=512w+32(512+128n+128|B|) bits. All labels are computed from the packet, the response offsets on L and F and setup slots listed in the second test, independently of S on averaging. The peer products use precisely the additional slots of that test. Hence the conditional pair calculation is valid with these labels. As in rankloss.md the averaged equal-v collision mass on the passing submeasure after all labels is at most 2^(l+1000−k). Unequal v gives a uniform product difference over S by the low-plane argument of highkey.md. Thus the averaged relative squared deviation from the desired uniform product is ≤2^−2000. Including the discards, the variation cost of this step through the actual marginal is below 2⁻⁴⁹⁵.

Finally project each single-product comparison to precisely the common observable on J. At this stage the donor in that comparison is independent through **every** other required product, even those being released in other comparisons. For rankloss.md the six products can be replaced as one batch with all other needed variables kept. Telescope these variation bounds by successively averaging over the independent replacement coordinates, a contraction in total variation. This operation uses only projections of the same original prospective law. It does not concatenate incompatible conditional packet or key observations. Including the cost of the B₀ replacement and its projection back to the original retained marginals gives the stated price.
