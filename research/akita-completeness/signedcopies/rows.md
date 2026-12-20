# The response for periodic rows with either sign

Take the [signed-copy experiment](body.md) on the same [73,231 bytes](../refs/schedule-catalog.tsv#L94). The digit rows are $s_i V$, the signs have period dividing 16 and V has digit period
$$
 p\in\{1,2,3,4,5,6,7,8,9,10,12,14,16,18,20,32\}.
$$
Require the signed table itself to be admitted. The signs and the ordinary query are fixed before the experiment. In particular, no probability distribution on signs is used.

If V has [lane rank](../fiveactive/sources.md#the-root-test) at least three, then
$$
 \mathbb E[1_{R_2} D]\le257651\cdot10^{-9},
 \qquad \Pr[H_3]\le0.003950147 .
$$
These use the [original response charge](../residualrank/response.md) and the joint probability of reaching L3 and exhausting its 4,096 attempts. The second probability already accounts for the response. The large-field matrix rank is one throughout this class.

The [additional low-rank examples](../fewlanes/README.md#results-on-fixed-inputs) also work with the same choice of signs on the rows. In this table a scalar or polynomial repeated across columns describes digit columns. The all-ones example describes the original coefficients before applying the row signs.

| Base row V | Expected response in ppb | Joint L3 exhaustion |
|---|---:|---:|
| The family $P^{(d)}$, lane ranks 0–15 | 29,538 | 0.003730913 |
| Scalar 1 or alternating scalar $1,-1$ | 100,558 | 0.003799151 |
| $1+X^{16}$ | 44,803 | 0.003745581 |
| All original coefficients one | 87,119 | 0.003786241 |

## Signing the response and opening calculations

The following argument for the source projections works for a sign period dividing 256 and **all twenty** periods in [the unsigned calculation](../fiveactive/sources.md). It still requires the image laws below for the numerical result.

Multiply the L0 mask at row i by $s_i$ in the analysis. Each support and magnitude is preserved, and the independent fair sign law is unchanged. Thus the L0 response and its passage test use exactly the common sum in the unsigned experiment with V. All results based on that sum transfer, including the [two low digits](../fewlanes/projection.md) and [early cyclic templates](../fewlanes/sources.md). No identity between digitizing a negative and negating the digits is needed.

The early S1 rows that witness the [opening tests for blocks 12 and 13](../fewlanes/moments.md) are the same 60 rows as after this mask substitution. The tests use only that portion for the polynomial witnesses, while the high input price for the E0 part uses its original deterministic allowance. The projected opening estimates and their extra charges in columns 96–111 continue to apply. If an entire weak opening block vanishes, the early witness again gives the [same exceptional bound](../fiveactive/README.md#combining-with-the-300-images).

As before, fixing $x=VU$ leaves all first 256 setup entries uniform. A nonzero digit column also occurs in the tail and is a short unit. Each T0 image is the corresponding signed x. In each S1 column the four copies of each image slot have indices separated by 256. Their signs agree. The signs between different slots may differ. The [mixed-sign digit proof](../repeatcost/response.md#using-signs-without-duplicating-a-word) supplies the common-image comparison for the earlier L1 cells, a complete label of one sign for each dense marginal and the block-14 witness. All root labels are live. For the remaining physical openings, each required early row and each of the pure templates has a nonzero marginal outside the same rank losses. The row-60 boundary allows a zero row.

## Ten late products with the early products

It remains to check the common projection used by the signed moments. Put $n=6p$. The entire early row space lies in the space of n-periodic vectors on 256 columns. This inclusion concerns the responses, regardless of the signs. It does not constrain the signs of the eleven late templates.

In a pure image row $r=66,\ldots,76$ write $256r+c-16768=11i+u$. Advancing eleven rows advances 256 labels, preserving the sign. Perturb the first 256 words of x as in [the two-sign minor](../repeatcost/images.md#the-repeated-templates). For each word use pieces fixing all higher radix-eight digits of both signs. Only slot zero varies. On each piece the variation is a single field parameter, the projected polynomial of changes on 256 consecutive words. This parameter distinguishes all choices within a piece in each field. In column c exactly one template varies, with slope $s_i$. Its index is a bijective function of $c\bmod11$.

Apply the eleven differences of columns $c+n$ and c for $0\le c<11$. These columns exist because $n+11\le256$. All early rows vanish. In the slope matrix the column differences are edges joining the template for c to the template for $c+n$, with one nonzero coefficient at each end. Since n is coprime to eleven, the edges make a single cycle. Drop any template and take a spanning path, starting at the dropped vertex. The ten equations have full rank on the other ten templates by successive recovery from the omitted coefficient zero. This argument allows arbitrary nonzero edge signs.

The corresponding determinant has degree ten in the common parameter, with nonzero leading coefficient. Counting the pieces, eleven omissions and both fields gives exceptional raw mass at most
$$
          2\cdot11\cdot10
          \left(\frac{2(\lceil q/8\rceil+2)}q\right)^{256}<2^{-504}.
$$
Use this loss before exposing x, without a union over inputs. Any shorter template list extends to a ten-row list. Thus on each of the required comparisons the selected late products are jointly uniform with the selected independent early products. The late rows used by each pair are distinct modulo eleven. The separate low comparison uses eight distinct residues in two suitable blocks. The [placement check](rows.py) verifies both facts for all 512 columns.

The determinant allowance replaces the earlier $2^{-700}$ term and stays inside $2^{-39}$ after selection. The other [early exception terms](../fewlanes/sources.md#exceptional-mass) are unchanged. In particular a fixed passing L0 mask can still use each retained upper comparison for the [extra opening terms](../fewlanes/pricing.md#keeping-the-raw-mask-mass).

## The resulting prices

Apply [the first 280 comparisons](body.md), [block 15](point15.md) and the [period-16 comparison](sixteen.md), which includes the extra period-20 correction. These provide the required fixed-mask affine comparisons with four split singletons in the last block. The image loss and uniform zero-half allowance fit in the original $5\cdot10^{-12}$, including the weak-opening omission. No joint law of the two halves is used.

For an original whole-output response profile R in ppb, use the [four-split calculation](../splitprice/README.md#reusing-response-estimates). For the general separate pairs use $R=245630$ and $C=1438$. For the three-template examples the same calculation uses 253 or 167 according to earlier support. The new ceilings in ppb are
$$
    \lceil1.040720R\rceil+580+C,\qquad
    3703077+R+2+C.
$$
The latter prices the numerator directly with the image guard. The [replay](rows.log) reads both sets of previously checked prices. Run `bash check.sh` here. The finite calculation also tests the ten-pivot paths for each of twenty periods and eleven possible omitted templates. The comparison for arbitrary sign periods dividing 256 still needs a separate last-block proof whenever the required image hypotheses have not been established.
