# High row 29 from local ranks at arbitrary global rank

Use the same fixed data, nonzero input, setup and comparison as in [high29rank](high29rank.md). There is no restriction on global rank. Keep its notation J, p₊,p₋ and write p=p₊+p₋. For each high band j take H=[64j+4,64j+12). For a set E let r(E) be the sum over the two big signs of

    rank of native rows on E∪H minus rank on E.

Require at least one of the following inequalities for each tested band. The choice may vary by band.

* p+r(∅)≤7.
* p+r([1408,2560))≤6.
* p+r([640,2560))≤2.

Then all tested T₂[29] readings jointly project freely through the same observations as in high29rank, outside cost **2⁻¹⁷⁵**. The other T₂[29] bands can be retained. Run [profile29.py](profile29.py) and [digitline.py](digitline.py).

In particular this suffices for all six bands if the sum of native ranks lost on deleting [0,1408) is at most six, or on deleting [0,640) at most two. Indeed restrict native rows whose E coordinates vanish. Their projections into H have combined dimension r(E) and their kernel on H includes the p dimensions supported on J after ignoring [0,32). The tests are local, so they can also succeed for tables with no exterior freedom. For example take native unit coordinates at 1000 distinct big positions avoiding J and the six H, zero elsewhere, without regard to location of the remaining columns. Then p=r(∅)=0.

## Using the actual pure-sign ranks

Given T put Lᵢ equal to the rank of Y on pure big setup sign i through T and P₀. Work with d and the used signs of high29rank. Here d≥256 outside the earlier exclusion of [initial](initial.md), and p≤7 guarantees some used sign. Keep the simultaneous match and pure-containment exclusions on B and J. No lower bound on Lᵢ from a fixed packet is needed.

For the incidence estimate we may use the cost

    Cᵢ = 6144pᵢ + (1670 if d≥6557 else 2048).

To justify the improvement at high d, let e be as in high29rank. If e≥1, the saving of 4096e on recording determining slots already suffices, since the extra slot costs at most 2048 bits for e≤3 or 6144 otherwise. If e=0, the line at t=0 in that argument projects on B to a center fixed at T **independently of the determining values and the dual**. Indeed any two vectors in the native span matching the fixed entries off J have difference supported on J, hence zero on B. If none exists the line cannot occur. The center cannot be the observed B on the remaining paths. The projection along the line is nonconstant by the same match exclusion. Apply [affinebit](affinebit.md) through this center on negated binary slots, using the density bound of high29rank. This costs <2⁻²⁷⁰ per sign. It avoids any raw-packet support condition.

For a singleton active sign i take the incidence cost Cᵢ−32L₋ᵢ, where −i denotes the other sign. For two active signs use min Cᵢ. Let M be the largest applicable cost and put

    h=1024·number of used signs − max(0,floor((M+179)/32)).

As in high29rank the conditional rank of Z through T,Y,P₀ is ≥h outside cost 3·2⁻¹⁷⁸. We need one additional consequence if both signs are used. For either i the rank of Z on sign i conditional also on the opposite sign of Z is at least 1024−δᵢ where δᵢ=floor((Cᵢ+179)/32), when this is positive. Use the same incidence count requiring λᵢ≠0, with the opposite component unrestricted. For each v and reconstructed s the opposite component is fixed as well since πs≠0 on both signs. Each independent annihilator at fixed opposite value extends by a choice of opposite component to an annihilator without that observation, by linear factorization through its image. Hence the identical division by q^(δᵢ+1)−1 works with the single price Cᵢ, at cost ≤2⁻¹⁷⁸ per sign. The events are tested on the earlier marginal.

## Two counts on the H digits

Fix a qualifying choice of E, with r=r(E). Allow changes on H corrected in E through T. Before imposing Y, the permitted changes on H are given by reduced big-ring equations of scalar rank 1024r by elimination independently on the two signs. After imposing Y the constraint dimension on H is at most D=1024r+d. All these spaces are known at T.

First use the direct count. The intersection with either pure small dual sign has dimension at most

    (D + min(d,c))/2,    c=0,2047,6646

in the three choices of E respectively. Indeed for no corrections the full factoring proof in high29rank applies. For the far correction remove the A₀ equations on the lifted changes. The B₀,D₀ formal maps only see H, so the remaining equations factor on each pure small sign as before. Adding back A₀ increases rank by at most min(d,2047) and intersection by at most that increase. In the last case remove all Y before factoring and then add back at most d dimensions. The two direct margins on the logical digit arrays are therefore

    32h−4096−4D,    32h−2048−4(D+min(d,c)).

If both are at least 200 this gives the comparison for this band by the last argument of high29rank.

If a direct margin is insufficient, the checker ensures both signs are used. Choose i attaining the maximum singleton cost and write j′=−i, L=Lⱼ′. Use only pure big setup directions of sign j′ on H∪E, through T. Before imposing Y they project onto at least 8−r big sign slots of H. Imposing Y adds at most L scalar equations on this section. Given T,Y,P₀ and sign i of Z, the first 1024 scalar words of Z are uniform on an affine space of codimension ≤δⱼ′, with the last 1024 given by their translates times ±ι. Use the full 1024-word grid at price q^δⱼ′ for this calculation.

Apply the degree-four field argument of [digitline](digitline.md) to these eight big slots of logical Z digits. At a fixed output dual with a=1,2 active small signs, the pullback on the native section before Y has rank at least 128a(8−r) **over the degree-four field** on the digit variables P(x) there, by selecting pivot big slots. The correction on E uses no target slots. For annihilation after Y it must lie in an at most L-dimensional scalar dual span. Enlarge this to its degree-four span at loss ≤L in degree-four rank. All these tests are fixed at T, since Y is a map fixed at T and the setup section uses only native rows. The paired digit estimate thus gives margin

    15(128a(8−r)−L) − 32δⱼ′ − 2048a

after the grid price and counting q^(64a) duals for one support. The checker verifies both margins ≥200 whenever needed.

For the finite check take r at the largest allowed value and d at right endpoints where C and the used signs stay fixed. Use each possible maximizing singleton and its opposite rank L in turn. The larger of its cost and the two-sign cost gives the actual M for the maximizing choice. For larger L the direct margins never decrease, so the loop stops on reaching their target. When the two-sign cost dominates, the same test covers it. Sum the earlier exceptions and at most 6·3·2⁻¹⁹⁹ for the two counts, choosing only one method at T for each band. The changes on E never reach any T₂ product or change P, so successful band directions work together even with different E.
