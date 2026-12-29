# All columns on one stripe

For each quarter test of quarterbands, move all logical coordinates on its chosen stripe in **all** 22 columns C into B. Include the full response interval indicator on those sites, even when some of their planes do not occur in the 64 slots. In the Fourier phase use just the planes present. Keep A on the other stripes. By stride the raw words touched by each stripe are disjoint from those of the other stripes. All words of this stripe can use the full-field reference law with no shared digits held. They need not be independent of A.

Take T to be the native readings used by the selected stripe on C. Now P has 744 groups of 64 readings each, or 47,616 readings on 128 touched packets. Let m be the conditional rank deficit of T after holding other stripes on C. Let S be all 64 setup slots of this band. Use W=Φ(P), the actual image from T. As in localrank put h equal to the sum of the two supported K-ranks, using these 128 packets and this S. Take

    d=min(dim Wₛ,64h).

Indeed the direct supported-subspace argument of localrank applies without the 1024 translation. On each sign after dividing by the common factor the target is still supported on 64 permitted positions per K coordinate per slot. The whole or partial set of planes in each column does not change that support. Here the K-rank is measured over **all four** K coordinates of each selected setup slot. In particular if the 128 native multipliers are independent over L on each factor, each supported K-space has dimension at most 64 since an independent K-basis in the packet domain remains L-independent in the image. This gives h≤128 and also m=0, but the two actual tests are weaker.

On the four passing corners the projected B digit vector belongs to a space of dimension at most d by the same injective adjoint and simultaneous-translation argument. Recompose the three planes of each **complete** column and forget all remaining entries of this digit vector. Its resulting subspace has dimension at most d. This gives exactly the required linear projection condition on the raw arrays of the complete columns. Words used only on incomplete columns can be retained as additional variables of rank contribution zero throughout the two-basis proof.

Use the onlywhole estimate with ℓ counting solely digits in complete columns, D the sum of min(10,ℓ) over T and N the number of nonzero ℓ. The sufficient condition is

    325(D−44d−20m)−14N ≥ 4400·2756.

The checker [fullstripe.py](fullstripe.py) gives N=43,520 and D=412,160 for r=1,4,10, and N=45,568 and D=432,640 for the other rows. Thus at h=128 one may pay m≤626 and m≤1645 respectively. At m=0 the permitted h reaches 132 and 139 respectively. The sum of h over the ten disjoint bands is at most 256, so at m≤626 at most one band per stripe can fail this sufficient condition. If one fails, it still needs another argument. This is a marginal comparison per quarter with the original indicator and charges.
