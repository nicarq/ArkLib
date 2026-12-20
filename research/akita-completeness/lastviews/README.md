# More comparisons for the ten outputs of block 29

Fix any admitted table and ordinary query before the [honest ideal experiment](../historymass/README.md#experiment). The [73,231-byte plan](../refs/schedule-catalog.tsv#L94) is unchanged. For the original term in [the joint charge](../interiors/price.md) we have
$$
 \Pr[H_3]\le0.003899826+\mathcal L'_{20}+\Delta_{104}
                  +\mathbb E[1_{R_2}D].
$$
Use the same capped missed charge, with a miss in block 29 now requiring failure of the tests below **and** all [earlier tests](../interiors/ends.md). The tests here use no rank or tail hypothesis on the input. A miss remains possible. The extra comparison cost below $2^{-54}$ fits within the displayed rounding. For [one explicit support condition](address.md) all ten positions can be dropped entirely. That condition permits 945 active root rows, arbitrarily repeated or independent, including examples with zero tail. The general sizes of the remaining terms are open.

## One observation order per position

Use the raw proposal law through L1 with independent coins fixed. Use the L0 observations through both binary stages fixing all of $S_1$ as in [the end tests](../interiors/ends.md#observations-common-to-both-orders). Each new observation below is affine with its coefficients determined by the previous observations. The conditional tape is uniform on the resulting affine fiber. Ignore unrelated stops. In particular the L1 response relation uses its ring value before any truncation, since its response digitization is outside this block.

Write $U$ for the shared setup in 2,048-word entries. A physical output $a$ reads the 64 entries starting at $64a$. Inside block 29 use [the actual products](../moving/history.hpp#L160) and [the slice cuts](../law/prefix.hpp#L105).

| Big offsets, end excluded | Contents |
|---|---|
| $[0,12)$ | T, the final 3,072 T1 words, eight radix-16 planes each |
| $[12,14)$ | Consistency |
| $[14,27)$ | High halves of A1, four B1 products and D1 |
| $[27,43),[43,47)$ | Bits of F and H, the B1 and D1 reductions of lengths 1,024 and 256 |
| $[47,48)$ | Two width-128 high halves |
| $[48,50),[50,52)$ | Bits of F' and H', the two width-128 reductions of length 128 |
| $[52,53)$ | Two width-64 high halves, then padding |

The last two stages are [the binary chains](../moving/history.hpp#L74). Use these decision times in order. Test each position separately. At each time evaluate the **directions** of the following hypothetical restrictions. On failure proceed without making those additional observations.

1. After $S_1$, hold all T1 except T, the second half of row 108 and all of row 109. Consider the enlarged affine readout of T, the 2,047 high words of A1, the first three B1 and D1 ordinary products and the part of the fourth B1 ordinary product **omitting** the terms using T. Each width-256 ordinary product has 511 words. A1 reduces to zero identically and is linear in the tape once $S_1$ and the masks are fixed, even with T variable. All omitted terms use $U_{212},\ldots,U_{223}$. Holding those entries allows reconstruction from T. The enlarged readout has length 7,674.
2. After all T1, consider A1 high and all five complete ordinary products. Use high coefficients and reductions as coordinates for the latter five. These are invertible linear coordinates because a polynomial of degree at most 510 is determined by its 255 high coefficients and its reduction.
3. After all T1 and the five reductions F,H, consider the six earlier high parts and both ordinary width-128 chain products, in high and reduction coordinates.

Use the forward test or a reverse test below. At the first time hold $U_{[212,224)}$ for both tests. At the first two times hold $U_{[0,16)}$ and at the third hold $U_{[0,2)}$. These entries suffice to run all downstream chains from the readout. The directions for the stated readouts can be computed without these held values, since the fourth ordinary product omits the variable terms at the first time. In the reverse tests also hold the target band. Holding entries means intersecting directions with the kernels of the corresponding coordinate observations. On success take the indicated observations and average on those fibers. Otherwise try the earlier end tests after these three decision times.

In particular failure at a decision time is known on every later test fiber, including those of the earlier end tests. Use a fixed tie rule before exposing the tested readout. Thus the uniform reference term for a position is used only once on disjoint branches. Apply the early selection comparison on nonnegative integrands, dropping unrelated restrictions separately on each branch.

## Forward test

Take the entire indicated affine readout of scalar rank $D$, or use the rank of any subreadout recovered by the selected whole physical cells and the held data. Include the whole readout in the observation span $P$, together with all observations made through this test. Its linear parts are fixed before this readout. For one nonzero output character with at most twelve active coordinates, cancellation fails only when the corresponding pullback belongs to $P$.

Intersect $P$ with functionals supported on the target band and confined to the active small field factors there as in [the forward comparison](../interiors/ends.md#before-exposing-the-band). Project onto the selected cells, undo multiplication and packing as in that comparison. For both factors one scalar digit pivot costs four bits and a binary pivot costs one. For one factor the corresponding pair pivot costs eight or two bits. A pair identifies both short values since $2\cdot15^2<q$ and the paired coefficient uses a square root of minus one. Select cells that are entirely binary or entirely radix 16. One may use a uniform upper bound on pivot cost, for example twice the one-factor dimension for a binary-only projection. The cost bound must hold for each character, and the **decision** is common to all characters. Minimize over pivot choices if desired.

Accept if the pivot cost is at most $32D-528$ in every case. For instance on F,H bits the condition is $\max(h_2,2h_1)\le32D-528$, with the projected dimensions as in the earlier test and $D$ the rank of F,H. At the first time the projected cells for the entire enlarged readout are those for T, the ordinary high parts and the F,H bits. They recover even the truncated fourth product by subtraction with T and the held tape. Chain multipliers may depend on these values. Their tape was held explicitly, so no value-dependent pullback space was used in this test.

Each listed pattern costs at most $q^{-D}$. Since $(2^{32}/q)^{7674}<2$ and fewer than $2^{450}$ characters are tested, the ten positions cost at most $(251/250)10\cdot2^{450}\cdot2\cdot2^{-528}$ in exceptional probability. Use the first qualifying test, so this union is over positions on their disjoint branches, with no extra count for choosing a restriction.

## Reverse tests

In the reverse direction hold all other readout coordinates and consider the following pools. Use **coordinate axes in the joint direction** for the first table. This means that one may move each named scalar leaving every other coordinate, even inside the pool, fixed. For the second table use the scalar dimension of the indicated pool after holding its complement. In each case only the directions are inspected before selecting the test.

| Pool | Positions | Words available | Axes required | Moment half-order $k$ | Offset budget $e$ |
|---|---|---:|---:|---:|---:|
| T from its third big entry onward | $a=0$ | 2560 | 854 | 14 | 766 |
| T | $a>0$ | 3072 | 639 | 13 | 766 |
| F | all | 1024 | 141 | 11 | 255 |
| H | all | 256 | 137 | 10 | 255 |
| F' or H' separately | all | 128 | 53 | 4 | 63 |

| Pool | Positions | Words $n$ | Rank at least | $k$ | $e$ |
|---|---|---:|---:|---:|---:|
| T | $a>0$ | 3072 | 3048 | 9 | 766 |
| T1 row 109 | $a>0$ | 2048 | 2044 | 16 | 766 |
| Any two whole F slices | all | 512 | 487 | 6 | 255 |
| Any three whole F slices | all | 768 | 714 | 4 | 255 |
| F | all | 1024 | 888 | 2 | 0 |
| H | all | 256 | 227 | 3 | 0 |
| F and H | all | 1280 | 1109 | 2 | 0 |
| F' or H' separately | all | 128 | 116 | 3 | 0 |
| F' and H' | all | 256 | 227 | 3 | 0 |

### Which phases survive

Fix one nonconstant output character. For a chosen set of moving words $x$, the phase on the fiber, up to a constant of modulus one, has the form
$$
       \chi(\langle s,\operatorname{encode}(x)\rangle)\;G_{u,b}(x).
$$
Here $s$ means the direct physical setup multipliers pulled through multiplication, the character and packing. The function $G$ has modulus one. It includes **every** nonlinear downstream contribution. Its parameters $u$ are original setup entries disjoint from the direct multipliers used for cancellation, and $b$ is a tuple of at most $e$ field words. We will take a maximum over $b$ before averaging, so these offsets may depend arbitrarily on the shared tape. The encoder is the actual balanced radix-16 or negative-bit encoder. If a direct cell also contains fixed words, linearity of packing makes their contribution a constant.

* For F or H the moving bits enter the first compression step linearly. The fixed bits add an ordinary product of length 255. Its coefficients suffice as offsets through **both** stages. When moving a whole chain input no offset is needed for that chain. An entirely fixed chain contributes only a constant. For F' or H' the same count is 63. The direct bit cells of each pool are disjoint from all chain input tape entries, which lie below 16, and from every downstream output cell of the target.
* For T the moving digits also enter the fourth B1 product through $U_{[212,224)}$. The fixed part of that ordinary product costs 511 offsets. Its resulting reduction supplies slice three of F. The other slices add 255 offsets in the first compression product. Subsequent stages are determined. The D1 chain is fixed. The direct tape entries $64a+[0,12)$ always miss $[212,224)$, and for $a>0$ miss every chain input. Tape multiplying other output cells can be included in $u$.
* For $a=0$, never use the first two big entries of T for cancellation, since the second compression reads them. For the first compression, the moving slice of F uses precisely small tape indices $6,7,14,15$ within each of $U_0,\ldots,U_{15}$. This follows from bit index $1024p+768+i$, $0\le i<256$, divided by 128. Omit those four small multipliers from cancellation, putting even their direct contributions from moving words in $G$. That leaves planes $0,1,2,4,5,6$ of each selected T word. The fixed slice contributions at all other taps have already been paid in the 255 offsets. Thus the setup entries used to average the six planes are disjoint from $u$. Only after paying for the offsets may one use their original uniform law.

### Moment and affine calculation

For fixed $u,b$ and subset of $m$ moving words define $P(v)$ to be the normalized Fourier coefficient on the **full** $F_q^m$ of this phase at $v$, with either sign convention. Here $F_q$ denotes the field of size $q=2^{32}-99$. For a binary word put $L_k=\binom{2k}k^{32}/q^{2k}$. For a radix-16 word with $p$ paid planes put
$$
 c_k=[z^{15k}]\,(1+\cdots+z^{15})^{2k},
 \qquad L_k=c_k^p 16^{2k(8-p)}/q^{2k}
$$
with $p=6$ at row zero and 8 elsewhere. Then $\mathbb E_s|P(v)|^{2k}\le L_k^m$ on the original setup. Expand the power before taking absolute values. For every paid physical cell the signed sum of logical digits must vanish at each position by [the paired-coordinate calculation](../interiors/ends.md#after-exposing-the-band). In the one-factor case the paired differences obey $A+\sigma B=0$ with $\sigma^2=-1$ and $|A|,|B|\le15k$. Since $2(15k)^2<q$ both are zero as integers. This works even across two different words. Set unused differences to zero. The remaining phases can now be discarded by absolute value. Each bit has the central binomial count by reflection. For each paid plane the count is $c_k$, and omitted planes get all possibilities. Injectivity of the full encodings suffices.

For an axes test the chosen coordinates are jointly free once every other coordinate is held. The conditional bias uses $P(0)$. Take the maximum over all $\binom nm$ subsets and all offsets, drop the branch indicator and use the original tape law for the resulting nonnegative sum. The mean absolute bias on the branch is at most
$$
          \left(\binom nm q^e L_k^m\right)^{1/(2k)}.
$$
For an affine test set $m=n$. At codimension $c$ the uniform affine mean is a sum of $q^c$ Fourier coefficients times unit phases by orthogonality. Hölder costs $q^{(2k-1)c}$ on the powered absolute sum. Enlarge the remaining nonnegative sum to all $q^n$ slope choices **after** this step. With $J$ the number of choices of whole slices, the mean bias bound is
$$
          \left(J q^{(2k-1)c+n+e} L_k^n\right)^{1/(2k)} .
$$
This allows the actual affine space to depend on the same tape. No affine offsets need to be counted. In both bounds use the fiber inequality first, then take the maximum over parameters that can depend on the direct entries. The full-tape average uses independence only for the disjoint entries identified above.

Each bound is below $2^{-128}$ with $J=\binom4{n/256}$ for partial F choices and one otherwise. There are at most 16 charges per position, counting F' and H' separately in both tables. In particular no joint rank comparison between different target rows is used.

## Price and replay

As in [the missed-charge proof](../residualrank/README.md#charging-the-comparisons), each nonconstant coefficient of the uncapped comparison polynomial involves at most twelve output words. Sum the mean absolute biases against its [weighted Fourier mass](../frequencies/README.md) on each physical row. The sum of weights times norms over the ten actual positions is below $608910809276541719309$. The extra charge is at most
$$
 (251/250)\big(10\cdot 2^{451-528}
       +608910809276541719309\cdot16\cdot2^{-128}\big)
       +2^{-160}<2^{-54}.
$$
The final allowance covers the optional [static test](address.md). Apply it to the sum of actual misses capped at one. On forward rank failures pay at most one on the joint exceptional event. The reverse calculation instead pays a mean error for each fixed frequency, so there is no union over characters there. The earlier joint comparison ceiling of $139788128\cdot10^{-15}$ plus this allowance still gives the displayed reference. Outside the static condition these are sufficient tests only. In particular a prefix with the entire first 640 entries already determined by T0 need not have any surviving variation.

Run [`bash check.sh`](check.sh) in this directory. [bounds.py](bounds.py) checks the moment inequalities with integers, including the neighboring cutoffs at the same orders, [layout.py](layout.py) checks the placements and support example, and [price.py](price.py) recomputes the full reference rounding from the established ledger. [controls.py](controls.py) independently checks the support, finite product spans and a toy example where the affine slope and offset depend on the tape. The proofs of conditioning and cancellation are written arguments.
