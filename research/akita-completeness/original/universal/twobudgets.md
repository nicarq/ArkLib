# Combining two bounds on the same row weights

For r=0,3 and three requested bands use a=⌊D′/8⌋ and the minimum-drop procedure of [resample.md](resample.md). Take K=cost(a), k=K+163. The [lowmask.md](lowmask.md) tests on all 22 columns C work at p≥2⁻¹⁴⁹ and heavy threshold 2⁻¹⁵¹ as in [lowpair.md](lowpair.md). A heavy big-sign equation has at most two mask variables. Use [twobudgets.py](twobudgets.py).

Take the weights Gⱼ of [middle.md](middle.md) in decreasing packet length t, here using all t slots. Give each right partial packet an extra 256 bits in h(t), since it is a prefix meeting ⌊8t/11⌋ top planes. Use this improvement in both the scalar and fresh-sign bounds. Each free raw row costs at most 131328 bits since at least fifteen whole groups are present, by [longrows.md](longrows.md).

Put eⱼ=max(0,Gⱼ−k) and J={j:eⱼ>0}. Under failure of the sufficient tests on this J the following alternatives suffice to bound the rank.

1. The sum of eⱼ is at most k+6315.
2. The sum is at most 131499, and outside some two rows the sum is at most k+323.

Indeed the first limit comes from the affine test, leaving 6144 bits for a slot on the right. If that limit is exceeded and the one-free-row test does not already apply, only heavy equations remain. For every possible heavy support I use the test on J outside I. With j variables it needs weight strictly greater than (j+1)(K+33)+322. This holds if the second limit on the remaining excess is exceeded. Thus either the numerical alternatives bound the rank or one fixed J suffices, taking a union only over the possible supports in the heavy case.

In the cut formula of middle.md scale by 100 in place of 10 and use budget multiplier A≥100. Optimize each row with the penalty A eⱼ. In the first alternative add A(k+6315). In the second add

    100·131499+(A−100)(k+323)

and the two largest improvements in the row optima when replacing the penalty multiplier A by 100. This accounts for the two exempted rows and uses the two limits simultaneously. The hypotheses on slopes in the packet optimization are unchanged. Take the larger of the two final bounds with denominator 3200. As in the earlier staircase one can substitute an upper bound on k throughout, defining J at that value. The checker leaves D≤28360 under failure.
