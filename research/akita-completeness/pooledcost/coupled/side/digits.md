# A low side for every column

This argument uses the unchanged law and definitions in [the joint calculation](../README.md). The root matrix is nonzero. The zero-root charge is handled separately in `zerorow/README.md`. For each j choose one of the two low cells in L_j, as specified below. Denote its energy by B. The choice depends only on root support and j, before any random coins. In particular, it need not be a marked T0 or T1 cell.

A B0 slice consists of 128 consecutive root rows. Call the slice active if any of those rows is nonzero. Let the edge set be the **fixed 16 columns** j=384+3k for 0≤k<16. The following bound is on an actual expected hinge for the chosen side. Each column of numbers corresponds to a threshold t, with the hinge (B−t)₊.

| Root support and position | 0 | 896 | 3584 | 8064 | 14336 |
|---|---:|---:|---:|---:|---:|
| 1–7 active slices, off edge | 7166 | 6311 | 4119 | 1508 | 0 |
| 8 active slices, any j | 7811 | 6953 | 4720 | 1944 | 0 |
| 1–7 active slices, on edge | 8530 | 7677 | 5452 | 2553 | 0 |

More precisely, let μ be the unselected law with one set of early values, the shared ideal setup and one fresh unselected L2 mask set. Keep the original stops through L1. For any weight 0≤A≤1, including any restriction on the entire draw, the table bounds

$$
\mathbb E_{\mu}[1_{R_2} A(B-t)_+].
$$

The sharper numbers in `low.json` are divided by 10⁵, using entries 0,2,4,6,8 of each row. The bound extends by linear interpolation in t on [0,14336]. For each fixed raw choice of L0 coins on which the necessary root response is defined, the same bound holds integrating the setup and later coins, with early stops charged zero. Thus multiplying the right side by the raw mass of a restriction determined by those coins is also valid. No analogous multiplication is claimed for arbitrary restrictions.

For the reached law after L0 and L1 selection with **one unselected prospective L2 mask**, multiply the raw moment bounds by 1.003291. Apply `residualrank/response.md` after dropping any additional restriction by positivity, projecting away retries and retaining passing values, setup and the allowed fresh continuation. For nonnegative second moments multiply before taking the square root. There is no division by a reach probability, no per-prefix law of B and no selection at L2. All these estimates permit arbitrary dependence of different columns.

The first triple in each row below bounds the raw expected hinge, positive-part second norm and full centered second norm at the displayed center. The second triple does so for the reached subprobability. Every entry is an upper bound rounded upward. The full centered norm uses a separate nondecreasing majorant. These estimates also apply to a prefix conditional mean by Jensen, after integration over prefixes.

| Class | Center | Raw hinge | Raw positive norm | Raw full norm | Reached hinge | Reached positive norm | Reached full norm |
|---|---:|---:|---:|---:|---:|---:|---:|
| Off edge | 4816 | 3401 | 5040 | 6278 | 3412 | 5048 | 6288 |
| All eight | 4816 | 3956 | 5600 | 6640 | 3969 | 5609 | 6651 |
| Edge | 4816 | 4655 | 6279 | 7116 | 4670 | 6289 | 7128 |
| Off edge | 9632 | 1131 | 2307 | 9632 | 1135 | 2310 | 9648 |
| All eight | 9632 | 1458 | 2619 | 9632 | 1463 | 2623 | 9648 |
| Edge | 9632 | 1915 | 3001 | 9632 | 1921 | 3006 | 9648 |

## Why one B0 output is available

Work on the full raw setup marginal at the one selected active slice b with 0≤b<8. Write R_D for F_q[X]/(X^D+1), q=4294967197. Observe the 128 T0 images in this slice alone. Each uses the same big setup tape and is a fixed short root row times this tape over R_2048. Let r be the sum of the ranks in the two CRT components. Then the number of equiprobable observation values is q^(1024r) and r≥2. Indeed, the order of q modulo 2D is D/2 for D=256,2048, as checked in `lowprofile.py`. There are two field factors, with X^(D/2)=±i for a square root i of −1. A pair (a,b) mapping to zero has a²+b²=0 modulo q, forcing a=b=0 for short pairs. In particular a nonzero root entry is a unit. This is the short-unit argument of `carry/argument.md`, section Local linear observations.

With the observations fixed, the reduced B0 output in R_256 is linear in the tape. Its inputs are the balanced radix-eight digits of the observed images. Per `seven/setup.md` and `moving/history.hpp`, each image uses 88 distinct degree-256 taps, exactly eleven whole big slots, disjoint within the chosen slice. Other slices can share the same slots. Do not expose their outputs. The reduced map fails to be onto on a setup fiber only if some nonzero scalar functional y on R_256 pulls back into the observation row space.

For each fixed y the map from an observation value to its full pullback is injective. If any digit tap differs then its difference has coefficients of magnitude at most seven and is a unit in R_256. Multiplication by it preserves the nonzero functional. The corresponding pullback tap changes, and the digits decode all observations. In the observation row space at most r big positions determine a scalar dual, by taking component pivots separately in the trace pairing and uniting the pivots. For the pullbacks in question each pivot has at most 8^2048 possible values, since it uses only that big slot's digits or is zero. There are fewer than q^256 choices of y. By the counting principle in accepted `PooledCost.BitProjection.exceptional`, the bad probability is bounded by

$$
q^{256}\left(8^{2048}/q^{1024}\right)^r<2^{-44000}.
$$

In the theorem, encode each pivot by its local digits with a default outside the occurring pullbacks, and restrict admissibility to actual pullbacks in the row space. On each remaining fiber the reduced B0 output is uniform by translation in the setup kernel. The 256 coefficients of its negative in canonical field representation compare to independent 32-bit words at density ρ=(2³²/q)^256. One fixed bit plane is therefore dominated at this density by a grid of independent fair bits. This comparison is marginal. First remove every other dependence on the setup by a pointwise upper bound, then use the comparison.

## Which side to choose

Use the first F0 bits of the reduced B0 outputs in the S1 suffix. Their physical order is from `independent/sources/akita-params/src/compression.rs` around line 440, `witness/tail.rs` around line 442, `denseb/setup.md` and `moving/history.hpp`. The bit plane t of slice b starts in row 109 at slot

$$
 c=152+\lfloor(6+b)/8\rfloor+t
$$

with scalar offset 256a, a=(6+b) mod 8. This follows from the 50688 scalar prefix of the suffix starting at slot 128. For p=171j mod 512 and k=p mod 16 choose t in [0,31] so 48c+k equals p modulo 512. This is unique since 3 is invertible modulo 32. Use the low cell on channel (48c+k) mod 1024 and the S2 input at index 48c+k. Accepted `Pool.FZeroWindow` proves the address identities in `bit_placement`, `covers`, `paired` and `every_column`.

The edge case floor(p/16)=8 is exactly the stated set j=384+3k. This is where c may be 152 or 184. Everywhere else c is in 153 through 183, with the eight slices in order 2,3,4,5,6,7,0,1. The last two use the next bit plane. Inactive slices supply zero bits.

* With one through seven active slices off the edge, take the first adjacent pair of chunks with different activity and choose its active b.
* With one through seven active slices on the edge, take the smallest active b.
* With all eight active, take b=2 if k is nonzero and b=3 otherwise. Thus s=(8k−16a) mod 128 is nonzero in this case.

These choices precede all random draws. `coverage.py` checks the choices on all 255 nonempty slice masks and 512 columns.

## Parity at L1

At the chosen logical input cell write x_(16u+ℓ) for u<8 and ℓ<16, taking balanced low residues of the L1 response even on failed L1 decompositions. The rest of the prospective S2 input can be filled arbitrarily on these failures before drawing L2 masks. On actual L1 success use the true full S2 input. Drop subsequent constraints initially, before a signed parity calculation. Condition on the setup and all L1 masks other than row 109. For a nonzero binary label λ on x, the phase (−1)^(λ·x) has a fixed offset and a parity on the unfiltered row-109 support. Its signs and any negacyclic sign flips disappear modulo two. The coefficient at shift s−g modulo 128 reads

$$
\sum_{u,\ell}\lambda_{16u+\ell}\,b_{g+u,\ell}\pmod 2
$$

where b is the 16 by 16 bit chunk. For g=0 through 8 these indices stay in the chunk. Accepted `PooledCost.FZeroWindow.in_plane` and `different` verify the nine addresses and distinctness. On the fair-bit grid these forms are independent because the first nonzero tap has a nonzero lane, giving consecutive pivots in that lane. This remains true when only the last tap lies in the chunk by taking the reverse pivot order.

Write u₀,u₁ for the least and greatest occupied taps. If u₁−u₀≤4 use 12 shifts starting from g=−u₀. If the next chunk is identically zero, use 16 starting at −u₀. If the preceding chunk is zero use 16 starting at −u₁. In each case the whole filter stays within the claimed chunks and the successive pivot bits stay in the active one. All other support coefficients may depend on these same bits. No conditioning on them is used below.

Under `refs/stream.rs` the support is uniform on the first 2^98 colex subsets of size 31 in 128 positions. Decompose into layers with h positions chosen from [0,n) and 31−h fixed. In a layer let d be the number of distinguished shifts still in [0,n). For L guaranteed shifts we may use just max(0,n−128+L) of them, except for the all-eight case where s≠0 allows the exact count for nine. For any realization with v ones among these d positions, taking absolute values gives an upper bound on the layer sum of

$$
\max_{v\le u\le n-d+v}
\left|\sum_l(-1)^l\binom ul\binom{n-u}{h-l}\right|.
$$

The forced phase and earlier offset disappear in this bound. Now average over v with law Bin(d,1/2) on the independent comparison grid. Sum over layers, divide by 2^98, apply ρ and add the bad mass once. The exact upper biases for nine unrestricted, nine with s≠0, twelve, and sixteen shifts are 0.272735556, 0.126294973, 0.118412272, and 0.037138462 after upward rounding. See `parity.py`, `lowprofile.py`, and the independent polynomial recurrence in `coverage.py`.

## From these parities to an honest L2 energy

Fix the entire L2 support set and a single L2 output scalar of the chosen channel. In the chosen S2 block let H count odd coefficients among its 31 selected shifted packed values. For 0≤r≤1 and a=(1+r)/2 expand r^H as a product of 31 terms a+(1−a)(−1)^bit. The Walsh weights are nonnegative and sum to one. This is the averaging principle in accepted `PooledCost.BitProjection.positive_weights`.

By the exact packing in `law/prefix.hpp`, there are 32 singleton parities and 48 disjoint pair parities read twice each. The total zero-label weight is at most a((1+r²)/2)^15. Indeed a single read costs a, two equal reads cost a²+(1−a)²≥a², and at most 15 pairs among 31 can be read twice. The total weight of singleton terms in the product expansion is 31(1−a)a^30. Each such term has a nonzero label of tap span at most four, including a packed sum or difference whose two logical coordinates have tap distance four. With e the general bias and e′ the improved bias for those terms,

$$
\mathbb E r^H\le e+(1-e)a((1+r^2)/2)^{15}-(e-e')31(1-a)a^{30}.
$$

Use (e,e′) equal to the 16,16 bounds off edge, the nonzero-s nine and twelve with all active, and nine and twelve at an edge with fewer active. Compute this estimate on the unrestricted extension before restoring stops. No random past restriction was used to obtain these Walsh expectations.

Given the inputs and L2 supports, expose all signs except the H chosen odd ones. They remain fresh fair signs. Their coefficients modulo 16 are ±1, ±3, ±5 or ±7, and the remaining offset is unrestricted. For hinge threshold t=224u let G_u(h) be the maximum expected (d(z)²−u)₊ over all offsets modulo 16 and all such multisets of h odd coefficients. `odd.json` gives 2^h G_u(h) by convolution, checked independently by `odd_direct` in `low.py`. This explicit count avoids any real-valued spacing hypothesis for the cyclic sums. For any m≥0,

$$
\mathbb E G_u(H)\le\max_{0\le h\le31}(G_u(h)-m r^h)+m\mathbb E r^H.
$$

`low.py` checks candidate slopes and rational r with denominator 100, using Fractions. Sum scalar bounds with weights 2−1_(4 divides index) and use Jensen with total weight 224 to obtain the displayed cell bounds. The same mask and signs can be shared by every other scalar.

For interpolation, the raw hinge is convex in its threshold. Join the five exact upper values linearly. Their successive slopes are nondecreasing in [−1,0] as verified in `coverage.py`. Add outer slopes −1 and 0. The slope jumps define a probability distribution on the five knots whose hinge transform is this interpolant. This distribution bounds any nonnegative increasing convex test on B by decomposing the test into a constant, a nonnegative multiple of B and positive hinges. Equivalently use chords on the knot intervals. The second-norm checks integrate (B−t)₊² and max(t²,(B−t)²) against this distribution. The latter majorizes the full centered square. The bound is an integrated marginal and cannot be used as the conditional distribution after observing a tariff.
