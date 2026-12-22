# Paying for a carried-middle input to the L2 low digit

The output priced here is L(p) of [README.md](README.md). The input is a carried-middle plane of an L1 response. Its address for S1 column c is 48c+16+k with k=0 through 15. For a T0 slot a=16768+11i+u, c=a mod 256. The physical side group is (3a+1) mod 64. MiddleLift.channel checks this placement.

At fixed passing pre-setup L0 choices, on the raw law through L1 including a fresh raw L2 proposal, one active T0 slot gives mean at most **6535** on this side. Two such slots in the same S1 column and distinct mask rows give at most **5426**. The latter does not require distinct setup images. The full selected ceilings using 1.003291, with thresholds 224 times 0,1,4,9,16,25,36,49,64, are as follows.

| Slots | 0 | 224 | 896 | 2016 | 3584 | 5600 | 8064 | 10976 | 14336 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 |6556|6346|5715|4880|3712|2788|1659|889|0|
| 2 |5444|5246|4653|3898|2841|2063|1112|596|0|

These upper bounds apply to the raw-mask hinge with reached prefix mass and to the hinge of that conditional mean by Jensen. Use a chord between adjacent thresholds. No threshold is a sampling rule.

## L2 signed characteristic

At one scalar and harmonic h modulo 16 choose the relevant L2 mask block, dropping the other conditional factors by modulus. Given S2, the absolute characteristic of that block is bounded by the colex mean of the product of |cos(π h y/8)| on its selected physical positions. This remains true under the actual negacyclic signs. Use [powers/argument.md](../../powers/argument.md) (1) to majorize it by the exponential of minus the sum of the losses 1−|cos|, with rates .245 on shifts below 121, .190 on shifts 121 to 125, zero elsewhere.

Let a be a logical digit. For odd h put g(a) equal to the table (0,.14644,.5,.14644) modulo four. For h twice an odd number use (0,.5,0,.5). On each packed pair a,b the two losses sum to at least g(a)+g(b). A singleton's loss is at least g(a)/2. For frequency four keep only the singleton losses with g(a)=1 for odd a and zero otherwise, with no half factor. Frequencies are symmetric under h ↦ 16−h. Use the trivial bound at eight. The checks in [lift.py](lift.py) use outward intervals on the whole 16-point alphabet. For the first two classes assign each logical member of a pair the lesser of the two rates and each singleton half its rate. For frequency four give singletons their full rate. Call these weights λ_j.

At every rotation the sum of λ is at least W=25.91 for the first two classes and 7.075 for the third. The geometry is checked on all 128 rotations, with no assumption of translation invariance of the mask sampler. For the first classes, within each of the eight times no normalized weight exceeds 1/11. For the third class, aggregate the four singleton lanes. The fraction in each lane is at most 1/3.

For any d≤11 in the first case, sample a time proportional to its total weight and represent its normalized vector as a mixture of uniform d-subsets of lanes. Indeed the probability simplex with entries capped at 1/d has exactly the uniform d-subsets as vertices. Two strictly interior entries admit opposite perturbations, and a single one is impossible by integrality after scaling. For the other case take any d≤3 distinct singleton lanes by the same argument and then choose a time within each lane proportionally. Thus the normalized weighted sum is a mixture of d-term averages, always on distinct lanes. Convexity of the exponential bounds the harmonic by a mixture of products of d factors of the following function on the 64-cycle,

$$
 f(z)=\exp\left(-Wg(\lfloor(z+8)/16\rfloor)/d\right).
$$

Here z is the raw integer L1 response. The logical middle digit is the balanced residue of the displayed floor. This retains the carry from the lower plane.

## Removing offsets without fresh setup

Upper round f at every integer input by the reciprocal of a positive Taylor sum for the opposite exponential. Use this upper function before the Fourier expansion. Write a_k for an outward bound on the absolute Fourier coefficient at k. The symmetry i ↦ −1−i makes the centered coefficient real. Define

$$
 D_k=\left|\frac18\sum_{x=-4}^3 e^{4\pi \mathrm i k x/64}\right|.
$$

For a frequency tuple, fix S1 and integrate the L1 row masks. Ignore all factors other than the selected row or rows in modulus. The other S1 entries may depend on the very same tape. In each chosen row, for each selected shift the sign average is a cosine of 2π/64 times the sum of the d labeled input values with the appropriate signs. No other slot in that row contributes to this column.

An active T0 image is a uniform 2048-word vector by the short-unit projection in [pooledcost/twosides/setup.md](../twosides/setup.md). One slot reads eight consecutive width-256 planes from at most two groups. At most one plane is a top digit. Within a colex layer with n free positions and k selected, discard the forced factors, all shifts hitting a top plane, and if needed additional free positions until n−min(n,b) good positions remain. Use b=16 when all times agree and b=23 for times in the same eight-tap interval. The latter union consists of at most 16+7 consecutive cyclic shifts. The number J of selected good positions has multiplicity

$$
 {n-\min(n,b)\choose J}{\min(n,b)\choose k-J}.
$$

The multiplicities over all layers and J sum to 2^98.

Compare a nonnegative square on the T0 marginal to the full centered 32-bit grid with density ρ=(2^32/q)^512. The ten lower radix-eight digits per word are independent uniform there. The d lanes are distinct. In one lane different retained shifts hit different logical entries. All dJ digit entries are therefore independent on this comparison grid, even when different planes use the same word. For a single retained shift the mean square cosine is at most

$$
  P=(1+\prod_i D_{k_i})/2 .
$$

For one slot apply Cauchy to the product, bounding its integral by ρ P^floor(J/2). For two slots, apply Cauchy across the two absolute row averages over the setup. Each squared row average is bounded by its support average of squares. Both marginals have the same retained-count distribution by construction. Hence use ρ times the average of P^J, without a joint projection assumption.

After expanding P^m the upper bound for each tuple sum at this J becomes

$$
 \rho\, 2^{-m}\sum_{t=0}^m {m\choose t}
            \left(\sum_{k=0}^{63} a_k D_k^t\right)^d ,
$$

where m=floor(J/2) or J. Average over J and minimize separately over d at each harmonic. The three first-case harmonic bounds rounded to millionths are (199532,41406,227627), and for two slots (56475,9787,168238). The scalar hinge transform is evaluated on all sixteen inputs in [lift.py](lift.py). For the mean the zero and parity contributions are 4928 and the other absolute weights are 7168,1792,448, by the second-difference formula in [pooledcost/twosides/setup.md](../twosides/setup.md). The raw table is in [lift.log](lift.log). MiddleLift.weighted_hinge, bridge, one_slot and two_slots give the finite Jensen and budget implications.

## A B0 high quotient in a carried-middle plane

The high quotient of a single active B0 slice supplies 255 independent words on its own good fibers, terminal word zero, by [pooledcost/slice/README.md](../slice/README.md). Use only n full lower planes from that slice in a slot. At common time there are 16n possible shifts. Discard the last time in every plane to avoid the padded lane 15. This gives b=128−15n in the previous expression. The singleton case never reads lane 15, so retain 16n−7 and take b=128−16n+7. The density on the 255-word comparison is smaller than the one already used. Add 14336 times 2^−199 for the bad fibers. The lower savings for n=3 through 8 are 1799,4254,6007,7048,7625,7995. The cases n<3 are unused. See [b0mid.py](b0mid.py).
