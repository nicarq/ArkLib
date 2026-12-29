# Three physical columns on the active branch

Use the fresh law of universal/outputlaw.md at any fixed input and ordinary query. Keep S (three passes) and a>0 from inactive/admission.md. The sufficient condition below removes all four-column terms from universal/orderprice.md. The [single-column lower bound](singlefloor.md) disproves the required weighted estimate for both settings. This is a written reduction with checked arithmetic.

Use the physical V of universal/orderprice.md including the binary allowance. Write U and C for l3/fourier.txt and l3/pairprice.txt in the same units, extended constantly beyond their last bins. At each tile take the first occurrence in rows 16 through 22 in universal/grouped.md. This always exists and is assigned to the tile's group. Call it structural when its source row has rank zero in that note. Let j be the bin of V rounded up in units of 50, capped at the last C bin. Use the index J=j on nonstructural columns and J=min{i:C[i]≥U[j]} on structural columns. Structural means identified before the setup, not merely observed to have zero energy.

Outside the grouped exception below 2^-18000, for each group separately the chosen nonstructural planes are jointly dominated by independent digit grids up to 1.001. Indeed the group has at most 20 products and the injection costs at most (2^32/(2^32−99))^2560. First fresh passes are included in reached paths. Each plane on its grid has E1 probability below 2^-34 by l3/spectrum1.md. Therefore the probability of at least five such failures in any one group is bounded by

    1.001 sum_m binom(8m,5) 2^-170,   m=6,8,10,10,10,10,10.

Including the grouped exception this costs less than .00755 times 2^-136. There remain at most 28 failures overall. Set D[0]=0 and D[i]=max(D[i−1],U[i]−C[i]). On nonstructural columns outside E1 use C[J] by spectrum1. On structural columns this price suffices by construction. Each remaining column costs at most C[J]+D[J].

Use either row of this table, with groups by type and residue mod d as in orderprice. The column count in each is m=432/d or 80/d.

    h       d   c     b upper   x upper    sufficient factor
    1024    1   154   .967334   .008644    2^14
     448    4   141   .966157   .009102    2

At each index i≥1 count N columns in the group with J≥i. The charge for the jump of C is N, for D at most min(28,N). For choosing the supporting line of orderprice.py use choice(q,m,3,c) where q is the larger of the reference tails

    n planes at 50i−49−h,
    n−1 planes at 50u−49−h,  u=min{v: U[v]>C[i−1]}.

Use the same 81000 truncation and rounding as orderprice. The second line reflects removing one structural zero and the change in J. The checker verifies that at every selected nondeterministic line the first reference probability is already the larger. For the D jump replace the line by 28 when this is cheaper than the rounded sum of intercept and scaled reference charge. Divide the sum of prices by 512 with the usual billionths conversion. This gives a fixed b and a variable H as in orderprice. The checker computes x by summing the rounded scaled reference charges. Only indices where at least one jump is positive matter.

It suffices that E[1_{S,a>0} H]≤2^(-136) x/16. A stronger condition at each used nondeterministic line of degree k is that the average probability over distinct k-subsets of the group of S,a>0 and J≥i on all k columns is at most 2^(c−140) q^k. No condition on the spectral events is needed in these probabilities. Indeed the supporting line uses binom(N,k), a sum of exactly these indicators. Bad admission outside the two exclusions forces b+H>.975. Thus in units of 2^-136 this part of the fresh mass including exclusions costs at most

    .00755 + x/(16(.975−b)) < .085.

Use only one line. The exact totals with the checked exclusion are below .078014 and .071870 respectively. This fits the a=0 allowance in inactive/admission.md. Run `python3 -B threeactive.py` here after the prerequisite checks for [grouped](grouped.md), [spectrum1](../l3/spectrum1.md) and [orderprice](orderprice.md).
