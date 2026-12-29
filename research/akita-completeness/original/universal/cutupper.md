# Testing the full A₁ and T₁ image on the cut sets before T₀

This prices the A* part of [beforef.md](beforef.md), including the entire upper A₁. It leaves the low P* products and the joint rank with them unresolved. Use the weak lift of [suffix.md](suffix.md). The following sufficient input tests involve only the request, ordinary query and root mask. Write L for (F,D₀ modulo its exterior image) as in [fourrank.md](fourrank.md).

* Require F rank at most 19 on each big sign.
* For each of the 924 cuts D of [beforef.py](beforef.py), require the full image of L to be attained on **each** of the two sets returned by geometry(D) in [cutupper.py](cutupper.py).

With these conditions, outside joint mass below **2⁻¹⁷⁶**, A* on each D has the full image of L times the entire ranges of the 45 remaining T₁, formal D₁ and upper A₁. This result alone does not need freedom of the 19 designated donors. If one also requires their freedom as in beforef.md, the rank bound forces every other F[0:61] multiplier to vanish. No estimate on the frequency of this class is meant.

## Geometry and projections

Let C consist of the ordinary cells of D in big positions [32,254), excluding [129,141) and [218,220). Use t=67 as anchor. The first test set B consists of intact degree-256 chunks selected in [141,218), taking big positions with most such chunks first until at least 222 are present. Outside **all big positions** used in B, at each of the 16 local cell indices there are at least 62 occurrences in C. The second test set is C minus 40 whole big positions, chosen from the at least 40 complete positions in C. Take first those containing no top plane for the raw digits of row 67, of which there are at least 12.

Fix a rank r for the joint anchor and upper dual as in [complete.md](complete.md). For r≤1170 take any homogeneous divisor G of degree r, up to scalar. We will allow a linear projection Π of the setup directions as follows.

| r | m | Π |
|---|---|---|
| 1…169 | 62 | mr coordinates of the projection modulo G outside positions of B |
| 170…600 | 60 | the same with m=60 |
| 601…700 | 40 | projection modulo G on the first m complete positions |
| 701…1170 | 33 | as above |
| 1171…2048 | 29 | all 2048m scalar coordinates on the first m complete positions |

In the first two lines take any deterministic maximal independent selection truncated to mr. To see enough rank, let G have multiplicity b at infinity. Within one position the first r−b and last b scalar coordinates span a space on which the projection is injective. Indeed divisibility forces the last b coefficients to vanish, and the rest has degree below the finite divisor degree. Summing the available coordinates over the positions outside B gives at least 62r. This argument constructs independent rows of the **remainder map**. Merely retaining a subset of raw setup coordinates might allow changes elsewhere to cancel their effect. In every case the two fixed tests show that Π is free through L by correction disjoint from its support. For the last line Π does not depend on G.

## Preliminary tests

First add the entire D₁ on B through L. The proof of [cuts.md](cuts.md) applies with 222 chunks and 19 equations, giving at least 70r−floor(511r/256) conditions for each small Hankel rank r up to 256. Use the interior opening comparison once for all D. This proves freedom of D₁ even through Π in the first two lines.

For r≤169, extend (L,D₁,Π) by T₁[65], then 109, then all interior rows 66…108 except the anchor. For r≥170 extend just (L,Π) by all 42 nonanchor interior rows. These latter preliminary tests need no D₁ control, and the remaining directions will be charged for D₁ and the boundary products at the anchor. In particular they need no omission of the varied row's opening slots. The first-line tests already prove full joint rank of all the nonanchor readings without Π.

Here are details of the probability calculation. Use the independently substituted B₀ marginal of [suffix.md](suffix.md). Each T₁ addition varies only its own interior raw field-word groups. The root quotient may change, but the affected positions in row 109 and its D₁ pair have been excluded. In the first line remove the two big slots of the varied interior opening when testing an interior row. For 65 use high positions [141,254) and for 109 use low [32,126) with correction on high. These high corrections exist through (L,D₁,Π,65) for changes of low directions preserving Π, since B corrects L,D₁ and 65 was added on high through Π. The correcting section and row 109 on high are fixed over the varied raw low groups. The fresh groups and all these exclusions are as in cuts.md.

For a set of a ordinary cells let b count distinct cells after folding local index j to j mod 8. Its projection onto a single big sign has dimension 128b. A dual using one sign acts by a perfect pairing there. Each scalar pivot on the projected raw multiplier specifies two short digits by the short-pair property, costing four bits. Both raw halves can be varied even if only one setup half is available. A dual on both signs instead uses the full dimension 128a at two bits per pivot.

### One-sign bookkeeping on partially occupied positions

For 65 charge the full scalar costs even when testing only one sign. Use a≥1082, b≥644, 19·2048+1022 earlier equations and the cost of Π. For 109 use a≥373, b≥241 with only Π charged, using the correction above.

For the interior list maintain an auxiliary kernel K on C imposing L, Π and earlier nonanchor **interior** products only, in the same order. In the first line this omits both boundary rows and D₁. At each step write u=32r for r≤1170 and u=0 otherwise. Set N=ceil((32768+u+500)/4). For either sign, if the pure subspace of K in that sign has dimension ≥N, require the next product on that subspace to be onto in that sign. This is itself a fresh one-sign test with at least 4N bits. It needs no assumption about a product's value or whether earlier tests passed.

Before any step, with c=rank Π, the dimension of K is at least

    T=(1686−60·16)128−511−c,

using 19 fixed and at most 41 preceding interior products. Each single-sign projection has dimension at least min(P,T−N), where

    P=(981−60·8−34)128−511−c            for r≤1170,
    P=(981−60·8−19·8)128−511−c/2       otherwise.

Indeed C has at least 981 folded cells. Before imposing Π, F on the projected sign costs at most 19·1024. To correct F on the opposite sign by pure directions use B. Its full image is available before imposing the pure restriction. The paired cells permit all their opposite-sign contributions by pure directions, and at most 34 unpaired cells remain. Thus at most 34·128 more conditions are needed. Now charge D₀ and Π by their full dimensions. In the last line instead delete the m full positions first at projected cost c/2 and charge both signs of F in full.

As each interior product is added, if the pure opposite subspace had dimension ≥N, the auxiliary test allows correction on it, so projected dimension falls by at most 1024. This explains the allowance of 41·1024 for previous products in P. Once the pure opposite dimension falls below N it remains below N, giving the bound T−N from total dimension alone. In the first line charge a further 32·128+4096+511 dimensions in both total and projected estimates for the omitted two positions, both boundary rows and D₁. Thus these bounds also cover the true direction kernel used in testing each interior addition. The checker gives at least 500 bits after all dual costs and u, including for the auxiliary tests. The number of choices of G is at most 2q^r. These preliminary tests are independent of the prospective L1 mask.

## The anchor and the upper reading

Apply the transposition of suffix.md at t=67 for each prospective valid L1 mask. Every joint dual induces a unique Hankel sequence, and the induced map is injective. Fix a nonzero sequence of rank r. Its homogeneous kernel divisor for r<2048 is among the G tested above. On setup directions preserving all the nonanchor readings, its equation rank on the raw anchor letters is at least

    R=mr                  for r≤169,
    R=mr−4607             otherwise.

Indeed the first line permits arbitrary Π through all earlier readings. In the other lines first preserve L and the 42 interior products, then charge the two boundary products and D₁. The last line uses complete positions with an unrestricted rank-r action on each before the charge. The independent mask multiplication is invertible. The nonanchor measurements on C are fixed over variation of the anchor groups, since the opening slots of 67 and the actual quotient effects are absent. Therefore no earlier success or mask selection is conditioned on in counting failure.

For the first two lines use the same r spanning raw columns in each big position after mask multiplication. At most 21r are top digits by the phase count. In the other lines use only the m selected complete positions for fresh columns. Each of the m−12 positions possibly containing a top plane has at most 256 top digits. The simultaneous digit count of complete.md with t top columns gives at least max(2R,floor((8R−2t)/3)) bits. Pay ≤4q^(2r−1) projective choices for r≥2.

At rank one use [hole.md](hole.md). At a finite nonzero point there are at least 32 occupied residues modulo 256, each giving independent groups of raw field words and full rank at least 62. At the endpoints use the even part of the number s of occupied mask classes with the colex mass bound there. The scalar functional after mask multiplication is the same on every position, so every residue used supplies the entire restricted image. Fourier and Hölder thus give the same rank-one bounds as in hole.md. The checker sums these estimates over all cuts and 4096 prospective masks with the grid densities, preliminary tests and opening comparison. No bound on failing the fixed input tests or remaining P* condition is included.
