# Using adjacent raw slots in the realized low-plane estimate

Take the same hypotheses and notation as blocklow.md. If every native block is active, with arbitrary rank and arbitrary occupancy inside each block, the mean of D is at most 6141, the RMS of D−4816 is at most 1789 and the fourth root of mean (D−4816)⁴ is at most 2805. Each bound costs at most 27·1.001·2⁻¹⁴⁸ + 2⁻³⁰⁰⁰⁰ on the original fresh submeasure. No condition on the root response or its support is needed beyond passage. This improves the final line of blocklow.md. It leaves the other planes and the full L3 cost open.

In each cohort of eight consecutive block indices k, first split the wrapping cohort at 64. Within each part partition the k by residue modulo three. For a group of width w∈{1,2,3} use all 16w cells. The late products still each use a single mask throughout. On each of the four L2 mask rows reading a low L1 digit, c=(k+64a)/3 now runs through w consecutive columns. Use only raw L1 rows b in which those w slots all come from one native product. The checker verifies m=48−4w such rows for each of the four choices.

Apply blocklow with r=4, retaining all these m rows in the L1 characteristic. The pullback η at the earlier row now has w consecutive 2048-letter columns with a common L1 mask. Choose a highest-order lane in one column. All w slots refer to distinct digit positions in a single uniform T₀ product. The 16 stride lanes are independent on the 32-bit grid. In the chosen lane across all w columns there are at most 16w top digits. Thus the joint density there relative to uniform letters modulo eight is at most 2^(16w), and the joint law modulo four is uniform. Indeed all lower digits are independent and uniform modulo eight, and even given every lower digit the tops of distinct words have independent translated four-way lifts. Apply the density on the nonnegative power, then use orthogonality just in the chosen 128-letter lane of the chosen column. The other columns now give phases of modulus one. Thus B in blocklow uses 2^(16w) in place of 2¹⁶ and all other characteristic costs are unchanged. The same T₁ and one-T₀ marginal comparison suffices.

Use the translated moments on 16w cells, with the same shared mask valuations as in blocklow. For w=3 the moments are the binomial convolution for independent batches of 32 and 16 cells on the auxiliary subgroup. The following are the output of spacedlow.py with universal on PYTHONPATH. The first three entries count late rows, width and groups.

    l   w   groups   mean D−4816   RMS   fourth
    5   2     4          1424      1851   2906
    5   3     8          1278      1784   2739
    6   1     4          1772      2077   3284
    6   2     5          1370      1776   2852
    6   3     6          1216      1703   2667

Weight the d-th powers by group count times w, divide by 64, and round the d-th root up. No joint independence between these 27 groups is used.
