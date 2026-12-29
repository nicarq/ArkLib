# Incoming product on 100 retained slots

Replace the incoming test in qproof.md by firstnew.py, with the following adjustments. Retain its notation P, H₀, L₀, H and O, with |P|=100, |H₀|=75, |L₀|=24 and d=1663. The temporary exclusions 218,219 are already absent, as are 192,193. Choose B of size 30 and the ordered list U of size 31 by choose(P). B contains ten high even positions of each residue, including an available pivot of row 34. On B alone the 26 fixed rows have full rank on both big CRT fields, except for the fixed-row cost already described. U is high, avoids B and uses at most three positions per residue modulo eleven. P uses at most thirteen per residue modulo eleven.

Use the rank-one test on all of P as before. In each even residue take a fixed pool of ten positions including an available leading pivot where applicable, and at least six further positions out of the at least sixteen. This costs at most 3·2^(33+9·32−96·6). As before the fixed rows cost two scalar dimensions and O costs thirteen.

For ranks below 333 use the following sizes for the specified set S.

    rank             size
    1                100
    2–63              70
    64–144            56
    145–187           42
    188–259           38
    260–298           34
    299–332           31

For r>1 take slots outside B, using H₀ first, with S=U for the final size. For all r<333 the extra prior test on S only requires variations v with Hv=0 there. The homogeneous form proof of tile.md gives fewer than 2q^r distinct kernels. Therefore in the earlier variable tests subtract 32r bits and keep a factor two in the union. This has no effect on the final projective count. For the ordered row tests 65,109,remaining use g=39,24,29 respectively. Indeed row 65 has 75−26−8≥39 dimensions before the scalar charges and the full rows have at least min(100−26−31−8,100−26−43−2)=29. In both tests charge d+|S|r scalar conditions. Variations on L₀ for row 109 can clear the 26 fixed products on B. Charge d plus r times the number of possibly affected S slots, namely all 100 for rank one and at most max(0,|S|−45) otherwise. The preceding row-65 test supplies any needed correction on H₀ in the kernel of these constraints. The low part of row 109 is the only part used for pivots. All the independence and temporary opening freezes of qproof.md still apply. The checker gives at least 1024 bits after the kernel union at each prior test.

For r≥333 test all preceding 70 big products on P minus the first 30 members of U, ignoring O. This set retains B, 45 high and all 24 low positions. Each sign has 19 high dimensions free for row 65 after the fixed rows. For row 109 vary a low position and correct the fixed products and row 65 on high slots. For each successive full variable row at least one free big dimension per sign remains since at most 69 products precede it. On each big CRT field it suffices to test a single selected direction over that field, chosen from the preceding kernel without seeing the pivot groups, with a nonzero coordinate on the indicated fresh part of the row. Failure forces the contraction on that entire field to vanish. There is no union over scalar functionals. On a slot with a nonzero multiplier we can pivot on 1024 lower coordinates, one of each pair separated by 1024 scalar positions. The one-field projection has proportional nonzero columns in each pair and its first half is a basis. The test therefore saves at least 2730 bits per sign, with internal word groups. This proves free projection onto those 30 positions on both signs jointly modulo the 70 products. Imposing O loses at most d scalar dimensions.

In all cases take identical r pivot columns of the raw row-96 dependence in each selected slot, before restricting to the surviving image. For 1<r<333 one sign suffices initially by coprimality and correction on B. O costs ≤13r dimensions by geom.md for r≤63 and ≤d otherwise. The variable products can be cleared preserving those images by the prior tests. For rank one and for large ranks use both signs as above. These same repeated columns restricted to the surviving image still span its dual, so only as many pivots as the indicated dimension loss need be discarded. The columns are chosen after the common invertible mask multiplication. A fixed pivot position hits a top in at most thirteen slots, or three on U. If n slots, loss e and top bound c are used, the remaining margin in bits is at least

    floor(((8n−2c)r−8e)/3) − 32(2r−1).

It is ≥186,190,256 for r=1,2,≥3 respectively, as checked. Thus use 4·(2^-186+2^-190+2048·2^-256) per proposal. The prior variable unions fit the old allowance, as only this one incoming test needs the additional kernel factor two, and for the large branch one common test without H suffices. No rank indicator is conditioned into the grid used for its own estimate.
