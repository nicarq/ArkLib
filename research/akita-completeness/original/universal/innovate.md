# All six high bands of each late raw row at arbitrary native rank

Fix any original input, query and returned root proposal. All six T₂ images on bands 4 through 9 of any one X₂ row 23 through 28 admit **one joint uniform upper comparison**, keeping structural zeros. These six comparisons are separate. Their common exclusion costs below **2⁻³¹⁹**. This uses the original setup at [Stock.foldParts](../StockFold.lean), without a lift. Run [innovate.py](innovate.py), [axis.py](axis.py), [twohalf.py](twohalf.py) and the checks in [everyraw.md](everyraw.md). No joint comparison with low bands or other rows is asserted.

## Which dimension matters

Use the notation P,T,G,Y,Q of everyraw.md. Thus R is the nine by 256 matrix of actual X₁ rows supplying Y and P is the first 256 big setup slots. T comprises only the distinct native readings used in these rows. B consists of the six high setup bands. After observing T let t be the sum of the two big sign ranks of Y on the remaining kernel. If u,v are the respective endpoint increments through the middle seven readings on the two signs, put h=t−min(u,v). By [fourbands.md](fourbands.md) at least 1024h scalar dimensions of Y are visible. Also t≤min(18,h+2,2h) and each sign rank is ≤h.

On each big sign let W be a fixed matrix of independent equations annihilating the projected setup directions on P through T and B, meaning its rows span the full annihilator. It depends on the native matrix alone. Write S for W stacked with R, and use rank without sign subscript for the sum over both signs. Let D be the loss of rank in projecting the setup kernel through T and Y onto B. The key inequality is

    D ≤ Q + t − rank S.

Indeed the full system T,Y has rank Q+t. Restrict its columns to the complement of B. The resulting row span contains the padded copies of R. It also contains the padded equations W because their linear combinations of native rows have support only on P and B before restriction. This proves the inequality by rank-nullity. The ranks here are evaluated at T before observing Y or B values.

If on either big sign the image R(ker W) contains a coordinate axis, apply [axis.md](axis.md) on these six bands. A coordinate axis means that one product on this sign can vary through all peers with T and B fixed. This test uses the actual projected kernel. Otherwise we prove

    Q − rank S < L,       L = min(17, 5 + max(1,h)).

Since L+t≤8 max(1,h), this will suffice.

## Scanning adjacent columns

For a nonempty interval J of the 256 local columns write S[J] for its columns of S. Write Q[J] for the two-sign native rank of just the packets met on J in the nine rows. On a common good event, in the absence of a coordinate axis, we have

    Q − rank S ≤ Q[J] − rank S[J].

Use this for the specified starting intervals below. Enlarge J one column at a time to the entire prefix. At any step at most one X₁ row starts using a previously unseen native packet. The packet boundaries have distinct residues modulo eleven in the nine rows since 256 is coprime to eleven. This includes the overall start of raw data. Fixed entries cost nothing.

Suppose the native rank increases. Then on **each** sign the new S column is independent of the preceding columns, except at negligible prior cost. Fix just the native readings already met. All entries of the new column except the possible new packet slot are known. Two different values of its projected entry putting the column in the old span would place the unit vector of this row, padded with zeros on the W rows, in the span. That gives an axis in R(ker W). On the branch without an axis there is therefore at most one such value. A projected slot determines the entire short slot by [marginal.md](marginal.md). The new packet has at least one free big sign conditional on the earlier packets. The slot consists of eight 256-word planes from at most two consecutive 256-word groups, jointly free from that sign. Thus prediction costs below 2⁻⁴⁰⁹⁴ by the centered grid count. In particular freedom on the sign used in the rank test itself is unnecessary. Both S increments together now dominate the native gain of at most two. Summing proves the inequality.

## Local rank tests

Use the starting column j of innovate.py, chosen so the first row's offset is 2 modulo eleven. Start at or after 128 for row 23. Write Jₖ=[j,j+k), 1≤k≤27 and Mₖ for the number of distinct native packets met there. There are n=9 raw rows, except n=4 on row 23. The checker verifies that the packet sets of the n rows here are disjoint, even for the longest interval.

We use the following sufficient condition for S[Jₖ] to have full column rank on both signs. Suppose at least min(k,h+1) of the n rows have all their packets there jointly independent on both signs. For k≤5 independence on just one common sign suffices. On each tested sign take the kernel of W[Jₖ] in the k columns, of dimension d. The indicated raw rows on this kernel have rank at least min(d,h+1) except for the small prior cost below. But extending by zero gives directions in ker W, so the rank cannot exceed h. Consequently d≤h and those rows exhaust its dimension, as claimed.

To check this generic rank, any prescribed scalar matrix of the selected entries over the sign field would be allowed formally with distinct indeterminates. Thus some minor of the stated size is a nonzero polynomial of degree at most nine, since a map on the d-dimensional kernel can be extended freely to the k positions. Use the highest-coefficient argument of [phase150.md](phase150.md) and the chunk count in [phase10.md](phase10.md). For each selected entry one 256-word nontop chunk suffices. On the full packet law these come from independent uniform field words before digit decomposition. At fixed other digits, the distinct chunk choices give distinct values of this entry on the tested sign. For any prescribed value, the number of assignments for the other digits of each such word is at most 5·8⁹. Apply the one-variable root count first where the leading coefficient is nonzero, then bound its vanishing recursively in the other variables. These bounds sum to at most 9(5·8⁹/q)²⁵⁶ since degrees in the successive leading terms add to at most nine. No conditional uniformity of a digit given all the others is used.

For the one-sign version, hold the opposite native sign of the selected packets. Each group of 256 scalar words is paired with its group four away in that packet. The checker selects in each slot a nontop chunk whose partner group is absent from the entire window for that packet. Thus all underlying groups used for these selected chunks are jointly uniform, after holding the coordinates of the free sign on the unused pairs. Different chunks may come from the same group, as in the full-packet argument. The partner coordinates that can change are absent. Hence the very same polynomial count works for **both** tested signs.

## The contradiction

Suppose Q−rank S≥L. We prove rank S[Jₖ]=2k inductively until the scan inequality becomes impossible. It gives Q[Jₖ]≥L+rank S[Jₖ]. At k=1 a native packet must be active since L>0. Its slot is nonzero on both signs outside the previous grid price. Thus rank is two. This alone rules out L=17 since M₁≤9.

For k=2 through 5, the larger native rank on Jₖ is at least ⌈L/2⌉+k−1 by the preceding interval. A basis on that sign omits at most Mₖ minus this number of packets. Each omission spoils at most one of the n rows. The checker verifies that enough rows remain for the one-sign local test, or the lower bound exceeds the packet count.

For each longer step, if the new packet increases native rank, both S ranks increase by the same prediction argument, applied now just to this extension. Otherwise choose a basis on each sign on Jₖ₋₁. Their combined omissions number at most

    2 Mₖ₋₁ − L − 2(k−1).

Discard any row affected by an omission and the row of a newly encountered packet if present. The remaining rows still have all their packets independent on both signs. The checker verifies that at least h+1 rows remain. Row 23 has already stopped before this step. This proves the next full rank by the local test. For each case 2 Mₖ<L+2k by some step no later than 27, the required contradiction.

The local bases in these tests can always be chosen deterministically from the native matrix. For each k and tested sign the same generic minor for the maximum required rank suffices for all h, by testing the full list of available independent rows against the kernel of W[Jₖ]. The checker allows degree up to 32 for the arithmetic bound.

## Reading the six images

For h>0 we have D<8h. At fixed T, impose the nine Y readings. Each individual band has loss at most D even with the other five bands frozen, by projecting the joint annihilator to that band. By everyraw.md the failure of full output rank on these directions costs below 2⁻²⁰⁰⁰ per band, using the conditional visible atom q^(-1024h) before observing Y. On success these six changes act on the six bands individually, so the outputs are jointly uniform.

If t=h=0 then the equations Y add nothing to T. Here D and the annihilator of allowed changes on B through T are fixed independently of the observed values. Use the same test with D<8 and the prior visible atom costing 1024 field words from any ordinary product of marginal.md. On this branch Y is already fixed by T. The rank price uses the earlier marginal, dropping the rank-zero indicator. In the absence of any ordinary product either the row is structurally zero or the only active packet is g=802 on row 28, by the checked lengths. For the latter use the ten-image result of [smallrank.md](smallrank.md).

The slot exclusions, one-column predictions and local minors use fewer than 2¹⁷ tests with the prices checked in innovate.py. Add the common earlier removal below 2⁻³²⁰ from marginal.md, at most six smallrank.md applications, the affine failures and at most 6·18 axis choices. Their sum is below 2⁻³¹⁹. Trim the marginal excesses as in [residue29.md](residue29.md). As in everyraw.md these observations precede the later nonce searches and their stopping indicators can be dropped for upper comparisons.
