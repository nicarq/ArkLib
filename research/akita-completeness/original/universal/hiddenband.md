# A marginal that cannot retain even the earlier response digits

This is a statement about changing the order of averaging in the honest [coefficient experiment](../Challenge.lean). There is a fixed nonzero input with the following two properties on the same experiment.

* On arrival at X₂ the ten T₂ products on row zero are jointly uniform, without any exception or density factor.
* For **each** band b separately, retaining just 528 specified cells of X₂ outside row zero leaves at most 2³⁸⁶ possible values for T₂[0,b]. Uniform field words give that support probability below 2⁻³⁷⁰⁹. These cells come entirely from the response Z₁. No T₀, T₁, openings, setup entries, proposal tables, chosen masks or additional rank tests need be retained. For all ten products together the retained cells leave at most 2⁵¹⁵ values, with uniform price below 2⁻⁴⁰⁴³⁵.

In particular, a marginal comparison as in [together](together.md) can differ from the comparison of [outerbands](outerbands.md) by this much, even with no structural zeros on the target row. Dropping the auxiliary setup observations still cannot give outerbands at arbitrary inputs. Nor can one repair that specific argument by moving the low bands, giving one separate list per product or ignoring the L1 mask choices. These conclusions concern comparisons for arbitrary nonnegative tests. They do not disprove a one-sided bound for the particular admission score, or the unconditioned separate-list comparisons.

## Input and layout

Use [StockSource](../StockSource.lean), [StockFold](../StockFold.lean) and [StockSampler](../StockSampler.lean). Set D=2048, q=2³²−99. For a native position (a,p) the input coefficient at

    D(512a+floor(p/5))+1

is d·128^(p mod 5). All unspecified coefficients are zero. Use (a,p,d)=(1023,46,8), and use ten triples with d=1, p=64b+63 and a the b-th element, starting at zero, of

    (1007,1008,1015,1016,1017,1018,1019,1020,1021,1022).

Each active native slot is the monomial dX. Take the zero ordinary query so the opening at root vanishes since the selected h=0 misses word 1. The root response at p is the corresponding expanded mask times dX without wrap. Its coefficients have magnitude at most 16. Its only possibly nonzero radix-eight plane has index zero if d=1 and one if d=8. Thus the ten unit slots give X₁ columns 122 or 250, whereas slot 46 gives row one, column 21. The image packet of row a starts at big slot 16768+11a, and the suffix is inside X₁ row 109, columns [128,195). All this uses columns numbered from zero and half-open intervals.

Run `python3 -B hiddenband.py` with assertions enabled. The checker enumerates that columns below 21 are empty, column 21 has just its one indicated entry and every column has at most six active rows. For each of the ten unit slots its entire packet occupies eleven columns [c,c+11) of a single row t and these columns have no other active entries. The pairs (t,c) in order are

    (108,197), (108,208), (109,29), (109,40), (109,51),
    (109,62), (109,73), (109,84), (109,95), (109,106).

Every root and L1 proposal passes since 6·31·4<1911. No mask in these computations sees the setup through selection.

## Uniform without the retained cells

In X₂ row zero the only possible nonzero big slot is the last one. It is the packed first digit of Z₁[21], which is a negacyclic product of the two expanded masks at root row 1023 and L1 row one, shifted by X. This slot is nonzero. Modulo two each mask has odd total weight, so the product evaluates to one at X=1. Taking the first digit preserves parity, and packing is injective over the integers.

At fixed masks these multipliers are independent of setup. In band b the row uses only the sixteen small cells of big setup slot p=64b+63. At least one nonzero packed multiplier is a unit modulo X¹²⁸+1 by the short-coefficient argument of [marginal](marginal.md), now with coefficient magnitudes at most 16 and sign factors of degree 64. Thus the product is uniform. The slots are disjoint across bands. This proves exact joint uniformity before L2 selection and upper domination on the later unnormalized submeasure by dropping that selection.

## Support with the retained cells

For band b retain the 11·3·16 consecutive ordinary cells beginning at 48c. They are outside X₂ row zero. The following count is of possible values on a fiber. It uses no probabilistic independence. Integer unpacking is injective and the three digits determine the actual Z₁ entries on passage. At any fixed L1 mask of row t, these entries determine the corresponding X₁ packet uniquely. Indeed the column has no other summands and the expanded nonzero mask acts injectively over the rationals modulo Xᴰ+1 by cyclotomic irreducibility. The packet gives a single T₀[a] by radix recombination. That product is exactly X times the big setup slot p in the field ring, so this slot is determined. Fix also the two masks producing X₂ row zero. Now T₂[0,b] is determined, with at most 129+128+129=386 bits in the three masks. For all ten bands the L1 rows t take only two values, so use 515 bits.

Use the indicator of this support as a test. Its true mass on arrival at X₂ is one and through L2 is at least 1−.0047198061 by the [early admission bound](../../carry/argument.md). Against the actual retained marginal times a fresh uniform product its mass is at most 2³⁸⁶/q¹²⁸. The same argument for all ten products gives 2⁵¹⁵/q¹²⁸⁰. Multiplicative density allowances scale these small prices. The field-count inequality also bounds the digit-grid support probability by injectivity of the representation. Consequently a uniform replacement retaining X₂ would have to discard nearly the entire mass. This example leaves open the route of integrating the image penalty separately and bounding only the remaining response test, without retaining the 528 cells during that image integration.

## Exact determination and an increasing energy test

For each specified band b there is even an example where T₂[0,b] is a function of just **544 cells of Z₁ digits** after packing. Every band of this row is still jointly uniform before these cells are retained. This uses a different request per b.

Put the constant −64 at native row 946, slot 5 and the monomial X at native row 7, slot p=64b+63. These come from the two field coefficients q−64 at D(512·946+1) and 128^(p mod 5) at D(512·7+floor(p/5))+1. Choose a Boolean ordinary query selecting j/5=1 and h=0, meaning only axis 11 equals one. The only nonzero root opening is a single −64 (q−64 in the field) at the start of row 946. Its balanced radix-eight expansion has only digit −1 at plane two, giving a constant −1 in X₁ row 65 column 21 since 11·946+2=8(5·256+21). The root response digits are confined to columns 32 and 122 or 250. The two image packets occupy row 65 columns [205,216) and row 106 columns [38,49). The suffix is unchanged in location. All root and L1 proposals pass by the same absolute bounds, here with root magnitude at most 128.

Thus Z₁[21] is exactly the negative of the expanded L1 mask on row 65 and is entirely in the low plane. This is again the only contribution in X₂ row zero and gives the exact uniform marginal as above. Negating the unpacked values gives that mask exactly. Its sixteen packed cells and the 528 packed cells from the eleven columns [205,216) determine the band product. Indeed the latter columns read just the second image packet, with the same mask as column 21. Hence there is no mask-choice cost in the fiber count.

For an increasing test let A mean that the sum of squared packed digits of the product is at least a specified threshold, chosen so its uniform probability p lies in [1/4,3/4]. Such a threshold exists. Under the full digit grid condition on every letter except one singleton, whose square has atom at most 1/8. Thus each atom of the sum under field words is at most (2³²/q)¹²⁸/8<1/4. Use a median. On the true experiment require A both on the product and on the value specified by the 544 cells. The joint mass through L2 is at least p−.0047198061. On the retained marginal times uniform the mass is at most p². Even density 1.01 needs additive error above .17, since p−1.01p²−.0047198061>.17 throughout this interval. Thus retaining the indicated cells precludes even this conditional increasing energy comparison, independently of which additional setup observations are dropped.
