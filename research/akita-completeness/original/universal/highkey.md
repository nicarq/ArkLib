# Response donors with fully exposed setup and actual D₂

Use [hashM.md](hashM.md)'s preselection law with the two B₂ fields already substituted, and the same exterior B₀ substitution at cost 2⁻⁷³⁷. For each J=[j,j+8), j a multiple of eight outside [208,240), [highkey.py](highkey.py) gives a separate donor Y(r,b) with r<12 and b≥4. The prospective variation cost is below **2⁻⁴²⁰** per interval. These are sixty marginal claims. Replacing the actual marginal of the other cells as well by the original one costs at most twice the stated amount. Use the following convention on prospective L1 failures. For the donor calculation only, use the balanced integer low digit of the L1 response on the selected columns L below. On admitted L1 proposals this is exactly the actual digit by StockSampler.admits and StockSource.representative. This convention permits dropping the L1 pass indicator before the comparison. There is no price for a prospective failure on a reached-path upper bound. All other calculations use the actual definitions.

The donor becomes an independent uniform product through every other X₃ cell on J, all ten setup bands, the prospective points and masks, **all T₁ and all openings of X₂, the full X₂ suffix and D₂**. More precisely, it can be kept through X₂ with just the indicated response columns omitted. All openings of X₂ and all T₂ products whose X₂ input rows do not meet the omitted columns can also be kept. Any additional data used for B₂ have to be eliminated before applying the comparison. It gives no automatic retention of the other products in the donor's own row, of the responses on omitted columns, or of other intervals' donor laws.

## Local sufficient conditions

For any set J write C for the ordinary columns of X₂ needed for the six X₃ response rows, namely floor((512v+k)/3) for v<6 and k∈J. Each big L1 column c supplies the 48 successive cells [48c,48c+48) at the start of X₂. Choose an interior native anchor row a, disjoint sets L and F of such columns, and Y(r,b) as follows.

* All L columns lie wholly in row r<12. No column in L or F touches C. No F column touches any row supplying a T₂ product on J. The only T₂ product on J from row r is the designated Y(r,b). Require |F|≥33. Openings from touched rows are permitted.
* Write n for the number of X₂ rows met by L and F together, counting both sides of a boundary column. For each of the 2048|L| raw X₁ letters in L of anchor a charge two bits for a top digit and 8/3 for a lower one. Require the resulting sum k rounded down to satisfy

      k − 32(512+128n+256) ≥ 1706.

* Require joint freedom of the native groups meeting L or F at a, through all other native words, D,Q₀ and all ten bands, as in hashM.md. These groups should contain raw native digits only. Let e denote the exterior letters of the selected groups, including crossing letters outside these columns.
* Use the high setup key S consisting of the big positions 64b+3c−64r for c∈L. Require that these positions be jointly uniform independently of P, the two subsequent setup slots s+1,s+2 for every s in S, the selected native groups, and the other X₁ inputs on columns L and F. More explicitly a sufficient linear test is the rank increment for S through P, those subsequent slots, the selected groups, all native words meeting those columns in other X₁ rows, and whichever of D,Q₀ are used in these columns. If a group crosses into another row its exterior letters already belong to the selected groups. B₀ after its substitution is independent and all other fixed inputs or compressed data on these columns are determined by the listed readings. A rank test can use just the relevant pieces of D,Q₀. This test does **not** hold the entire native vector.

These are two separate tests on the original setup before observing any data. There is no need to vary S on a fiber retaining all setup readings. In particular, the full-exposure unit example from hashM.md works. Take a=96 so the selected native indices exceed 639, and Q₀=0. The possible X₁ row-109 columns involving D lie in {151,152} or [184,195), all excluded in the checker. Indeed the upper D digits begin at column 151+3/8 and end at 152+3/4. The first D bits start at 184+3/4, with all remaining compression pieces ending before 195. A high key slot s in that layout affects native block s alone, at columns (16768+11s+i) mod 256, i=0,…,10. The checker forbids each such column from L and F. The proof needs only the rank tests, with no prescribed layout. Columns and the anchor can be chosen using the fixed input and root proposal.

## What is held

Write v for all anchor letters in L and w for the anchor letters in F. At fixed e and all other setup readings in the first test, their joint law is that of the independent packet conditioned only on e. Initially keep the additional linear-in-letters hash H=(T₁[a], actual A₁ quotient), whose output has at most q⁴⁰⁹⁵ values. Also keep the contribution of v,w to O₁[a], and the contributions of the touched response cells to each of the n affected X₂ openings O₂. Call this second list B. It takes at most q^d values, d=512+128n, by StockSource.openingEarly and openingTrace. The second contributions are computed on the actual response digits including the offsets from other X₁ rows. The changes affect no other X₂ data. Indeed all T₁ and all L1 openings and the actual A₁ are now determined, and with P they give the entire suffix. With O₂ also known and the setup bands held, D₂ and its binary branches can be retained.

For the conditional pair argument H can always be translated to remove the offset in the hash. The remaining map uses only P, the mask and v,w. Likewise B depends only on v,w, the points and masks, and the other X₁ inputs on these columns. The rest of the observations may use S arbitrarily, but do not change the conditional law of v,w before H and B. Consequently the pair of conditional copies given the retained data, averaged over those data, is independent of S **jointly with the other inputs for the affected response columns and the subsequent setup slots**. This follows by drawing the initial packet and the independent-of-S offsets, then drawing the copy conditional on e and the translated values H,B. No conditional uniformity of S given the full transcript is asserted.

## Collision cost on L

At fixed initial observations let p(v,h,u) be the joint mass of v,H=h,B=u. The conditional collision probability of v averaged over h,u satisfies

    Σ_{h,u} Σ_v p(v,h,u)² / p(h,u)
      ≤ Σ_{h,u} max_v p(v,h,u)
      ≤ (q^(4095+d) Σ_{v,h} p(v,h)²)^(1/2).

Zero denominators contribute zero. Average with Cauchy. The remaining sum is the probability that two copies at fixed initial observations agree in v and H, **before** conditioning on B. When v agrees, H equality tests only w differences against the key P. The packet pair depends on e alone, independent of P on averaging. Orthogonality as in hashM.md therefore evaluates q⁴⁰⁹⁵ times this probability by summing over all Hankel duals, now including zero, the probabilities of agreement on v and on the corresponding linear images of w.

For every such dual, bound conditional agreement by the best prediction of the two quantities from e. Extend the first packet to the full 32-bit grids at density below two. Fix all nonpivots, thereby fixing e. All v letters and r' pivots in each F column are then prescribed, where r' is the Hankel rank. The full-grid pivot count in local.md costs at least k+2|F|r' bits, including when letters in both sets come from the same native word. By [tile.md](../rank/tile.md) the nonzero forms contribute a factor at most Σ 2q^(2r') 2^(−66r') ≤ 2/3 relative to the zero-rank bound. Thus

    E Σ_{v,h} p(v,h)² ≤ 4·2^−k q⁻⁴⁰⁹⁵,
    Pr[v=v' after holding H,B] ≤ 2·(q^d 2^−k)^(1/2).

This permits large leakage from all affected openings. No uniform replacement of H or B on these fibers is necessary.

## Hashing the donor

Each selected low digit plane uses exactly one big key slot of S. Distinct v values give distinct low planes. Indeed the integer response modulo 16 in a column is translated multiplication by the anchor's expanded mask. It is a unit modulo 16 since modulo 2 the ring polynomial is (X+1)²⁰⁴⁸ and the mask has odd weight. Each raw letter range has width less than 16. Packing is invertible modulo q and the short nonzero differences are units in the small ring, as in grouped.md.

Only L changes the donor input. Its second and third digit planes use disjoint setup slots outside S. These slots are included in the second linear test above. They are distinct from S by the three-slot alignment, so the unit example still passes. Thus after averaging, for v≠v' the translation from the other two planes and all changed multipliers are independent of S. Contributions outside L cancel between copies. The conditional-copy collision over S is exactly q⁻¹²⁸ on distinct inputs. The averaged relative squared deviation is at most

    2 q¹²⁸ (q^d 2^−k)^(1/2) ≤ 2^(1−1706/2).

Cauchy with factor 1/2 and the B₀ cost prove the claimed bound. The argument applies before first-passing selections. If retaining any additional earlier tests, their dependence must be through the stated retained data or removed before this estimate.
