# Block 15 without a column activity test

Keep only the first two [root assumptions](comparison.md) and the same ideal honest experiment, fixed ordinary query and proof size. Thus the last 1,152 columns span in each large field and the sum of the two rank deficits is at most 47. The comparisons in [the full calculation](comparison.md) hold for **all 300 images** under just these assumptions. Including all groups, the loss after transfer through L1 is below $2^{-59}$. If any root column in $[0,213)$ is active, it is below $2^{-123}$. Only block 15 needs a new argument.

Use one prospective proposal per earlier level. Fix the independent L0 coins on a passing draw. Reuse the common auxiliary B0 inverse of [the response comparison](comparison.md#blocks-6-through-9), charging its failure there. Expose $T_0$ and the eight ordinary B0 products. On auxiliary success the entire prefix of 640 big entries is uniform. To see this, for any prescribed prefix change cancel its B0 increment at the eight auxiliary residues and then repair $T_0$ on the tail. This uses no scalar-column identity. The ordinary A0 and D0 products may change, so we retain their full costs below. In particular we do not require the prefix to remain free after observing the entire $S_1$.

## A nonzero early row

First suppose any of the first five rows of $S_1$ is nonzero. Their multipliers use just the L0 response, so this case is fixed by the earlier coins. With a nonzero root column below 213 this case holds except on passing mass at most $2^{-128}$ by the [one-mask argument](../fifteen/argument.md#root-conditions-that-suffice). All six slots at such a column are in the five rows.

Use [the block 15 readouts](../fifteen/argument.md#the-two-raw-readouts) with the same observation order, placing B0 before the five T1 products. Let f and t be the ranks summed over both large fields of the first four and first five rows respectively on the free prefix. Now $f=0$ or $2\le f\le8$, and $0\le t-f\le2$. If $f=0$ then $t=2$ since every nonzero short entry is a unit. Conditional on $T_0$ and B0, the four full products and the first half of the fifth have atom bound $q^{-1024e}$ with
$$
                e=f+\lceil(t-f)/2\rceil
$$
by [the endpoint projection](../fifteen/argument.md#rank-test). For $f=0$ only the first half of the fifth is needed.

The ten outputs have disjoint tape bands. If their joint map fails to be onto after all required observations, choose an active output a in a nonzero dual relation. With $f>0$ vary $64a+[28,64)$ and with $f=0$ vary $64a+[60,64)$. Repair B0 and $T_0$ outside the 640 entries. The five T1 pullbacks on these variations are rotation-stable of scalar dimension at most $1024t$, since neither repair touches the first 256 entries. A0 and D0 cost $2047+511$. Only the first binary observation on B0 bits can meet the longer strip, costing 255 more, and none meets the shorter one. Their restricted maps are already known from $T_0$, B0 and the fixed coins. On each strip the projected source recovers the stated readout.

Take $d=2813$ or 2558 respectively. The [packed list argument](../fifteen/argument.md#why-a-bad-pullback-forces-a-short-list) charges the whole d for either choice of active factors and half of the rotation-stable dimension on a single factor. The loss, including the choice of physical row, is at most
$$
     10q^{-1024e}\left(q^{128}16^{1024t+d}+2q^{64}256^{512t+d}\right)
     <2^{-2050}.
$$
Use the atom estimate before observing the rest of the products. On the full affine fibers that pass the rank test the ten outputs are uniform together.

## When all five rows vanish

Then the last 36 slots of the [block layout](../fifteen/argument.md#the-two-raw-readouts) are zero. We use offsets $[4,26)$ of each physical row, containing exactly the packed opening values $E_1[98],\ldots,E_1[108]$. Each of these eleven rows contains 512 raw field words, equivalently 128 words in $K=\mathbb F_{q^4}$. Neither the nonlinear row 109 nor the first four tape entries occur in the chosen strip.

Fix a candidate active output a. On $64a+[4,26)$ use the same B0 and $T_0$ repairs. The remaining restricted maps are A0, D0 and the first binary product on B0 bits, of total scalar dimension at most 2813. In particular, the maps are known after just B0, the fixed coins and the following conditioning images of $T_0$.

* Include all eight lifts of each residue $\lfloor(64a+j)/11\rfloor$ for $4\le j<26$, at most three residues.
* Include all eight lifts of each of the eight auxiliary residues.

An active dual again restricts only its own target. Using [the two lists](../partialrank/products.md#blocks-6-through-9) with no rotation saving, the packed strip must belong to a list of size at most
$$
           q^{128}16^{2813}+2q^{64}256^{2813}<2^{24554}.       \tag{1}
$$
The list can already be made on the smaller conditioning. Packing is invertible and the digits recompose, so this is also a list of raw openings. For the actual comparison finish the L0 observations through both binary stages, fixing all of $S_1$ and the block. It suffices to bound (1) before those observations.

Take all complete raw images i with the eleven slots starting at $16768+11i$ entirely inside any one of rows 98–108. There are 246, with indices 757 through 1011 except for the crossings. Thus every residue occurs at most twice. After removing the conditioning images at least 224 remain. Hold every other T0 image fixed. At auxiliary success the B0 values are uniform given all of $T_0$, so holding them adds no new restriction on these remaining images. The remaining raw words form a uniform affine space of codimension at most $1024\Delta$ over $F=\mathbb F_q$. Indeed the joint T0 space has that codimension, and fixing any other coordinates can only reduce the codimension measured on the remaining ones.

We prove that, outside one event of the independent E1 point, every specified raw opening array on these eleven rows has probability below $2^{-26146}$ on this affine space. This estimate is uniform in the held values, the affine direction and the requested array. It uses the [actual partial evaluation](../moving/points.hpp#L87). No independence between its eleven rows is required.

## Conditional digit counts

Put $k=296$. Write $c_b(d)$ for the coefficient at $k(b-1)+d$ in $(1+z+\cdots+z^{b-1})^{2k}$, zero outside its support. This counts signed differences d of two sums of k digits in consecutive intervals of length b with the same origin. Reflection of the second sum gives the coefficient. The maximum is $c_b=c_b(0)$ by Cauchy–Schwarz on the two sum distributions.

Each raw word is a centered field representative with eleven balanced base-eight digits. For a prescribed vector D of the eleven signed digit differences in a tuple of $2k$ words, the number of tuples is bounded by
$$
                  c_4\prod_{d=0}^{9}c_8(D_d).                  \tag{2}
$$
First count all lower-ten tuples satisfying their own ten differences. Fix one such tuple. The remaining top choices for each word lie in an interval of at most **four** consecutive integers, since the centered interval has length $q<4\cdot8^{10}$ and the allowed words are now a residue class modulo $8^{10}$. Pad each to four choices and translate its own interval. The requested difference changes by a constant, so at most $c_4$ completions remain. Across different lower tuples the top may range from $-2$ to 2. The argument never bounds that unconditional support by four.

## A common point estimate

Let $A_i\in K$ for $0\le i<16$ be the four-coordinate multilinear basis weights of the lanes. Let $W_h\in K$ for $0\le h<256$ be the eight-coordinate weights of the positions. All use the same independent E1 point. The chance that some lane factor vanishes is at most $8/q^4$.

Define $\rho(v)=c_8(v)/c_8$. For $0\le h\le249$ and $0\le t<7$ form
$$
    L_{h,t}=
      \sum_{\substack{v\in[-7k,7k]^7\setminus\{0\}\\
             \sum_{j=0}^6 W_{h+j}v_j=0}}
                 \ \prod_{j\ne t}\rho(v_j).
$$
The polynomial of each nonzero vector is nonzero by evaluation at a Boolean position, since $7k<q$. Its total degree is at most eight. The independent extension point therefore gives probability at most $8/q^4$ for the relation. Since $\sum_v\rho(v)=8^{2k}/c_8$, Markov and a union bound show that the bad point probability, including the lanes, is at most
$$
 p_*=\frac8{q^4}+
       250\cdot7\cdot\frac8{q^4}(14k+1)
                  \left(\frac{8^{2k}}{c_8}\right)^6.             \tag{3}
$$
On the good event every $L_{h,t}\le1$. The index t permits one digit without the lower-plane weight. A shorter set of positions can be embedded in the interval by setting unused differences to zero. If no top digit occurs, omitting any one weight only increases the estimate. The zero relation contributes one more.

## Fourier bound on the openings

For an additive character of the entire raw array let $y_{r,u,\tau}\in F^4$ be its frequency at extension position $16\tau+u$ of row r, with $0\le u<16$ and $0\le\tau<8$. Under uniform frequency averaging these vectors are independent. The actual point is held fixed throughout that average. A raw input word in native group b, at native index $16u+i$, has digit d in the following slot and tap.
$$
     11b+d=8j+\tau,\qquad
     h=16768+11\,\mathrm{image}+j-256r .
$$
Its contribution to the extension position is the digit times $A_iW_h$. This follows by writing its in-slot coefficient as $256\tau+16u+i$. Let $g_x(s)$ be the unit complex phase from the eleven digits of value s of word x for this frequency. With a fixed nontrivial additive character $\psi$ on F set
$$
          M_x(y)=\max_{c\in F}
             \left|q^{-1}\sum_{s\in F}g_x(s)\psi(cs)\right|.
$$

Apply the [deterministic affine bound](../affine/argument.md#a-deterministic-bound) to the conditional T0 space. The phase of the raw array is a product of those scalar phases times a constant. A fixed set J of surplus pivots, chosen from the direction alone, gives absolute bias at most $\prod_{x\in J} M_x(y)$ for every frequency. Here
$$
             |J|\ge224\cdot2048-2\cdot47\cdot1024=362496 .
$$
Fourier inversion bounds each atom by the average of this product over frequencies, **including** the zero frequency.

Fix one r and u. At each lane i order all complete images of r, including those subsequently fixed, and their eight native groups in physical order. Cut this sequence into bundles of five consecutive native groups, with a possible shorter last bundle. There are at most 23 complete images in a row, hence at most $16\lceil23\cdot8/5\rceil=592=2k$ bundles for r and u. Intersect each bundle with J only after making this partition. Retain empty bundles and pad with empty ones to $2k$.

For any bundle C so obtained we claim
$$
    \mathbb E_y\prod_{x\in C} M_x(y)^{2k}
       \le 2^8\left(\frac{c_8^{10}c_4}{q^{2k-1}}\right)^{|C|}.      \tag{4}
$$
Pay q choices of the extra scalar slope for each word. For fixed slopes expand the even powers and average over the eight independent frequency vectors belonging to r and u. Orthogonality imposes a separate equality of extension-valued sums on each tap. The remaining slope phases have absolute value one. Use (2) per word. After taking out $c_8^{10}c_4$ for each word, the residual weights are $\rho(D_d)$ for each lower difference and one for the top difference.

The five consecutive groups span at most 55 consecutive taps, including crossings between complete raw images. Within any single tap residue the positions h therefore fit in seven consecutive columns, with no repetitions. The lane i is common, and its factor is nonzero. The top digits land at residues $(11b+10)\bmod8$, distinct for five consecutive groups. Hence the remaining sum of weights on each tap, including its zero relation, is at most two by the good point estimate. The bound (2) has separated all digits, so we may multiply these eight bounds. Restoring $q^{-2k}$ per word and its q slope choices proves (4).

By Hölder over the $2k$ bundles the average for this r and u is at most $2^8 B^{m/(2k)}$, where m counts their words of J and
$$
                    B=c_8^{10}c_4/q^{2k-1}<2^{-45}.
$$
The frequencies are disjoint for different r and u. Multiplying gives the full atom bound
$$
             2^{8\cdot11\cdot16} B^{362496/592}<2^{-26146}.
$$
By (1) the union for ten output choices costs at most $10\cdot2^{24554-26146}<2^{-1588}$. Charge the common point event only once. This proves the asserted comparison on the all-zero early branch.

## Total and replay

Keep the charges from [the first calculation](comparison.md#cost-and-verification) for all other blocks. Replace its block 15 costs by $2^{-2050}+p_*+2^{-1588}$. The selected sum is below $2^{-59}$. For a fixed nonzero column below 213 use $2^{-2050}+2^{-128}$ instead, for a selected sum below $2^{-123}$. No branch of the analysis changes the sampler, its fixed input, the query or the proof size.

Run the following command in this directory with Python 3.10 or later.

~~~sh
bash check_opening.sh
~~~

[The calculation](opening.py) checks the two strip costs, label counts, bundles, central coefficients by inclusion and exclusion and the exact loss with selection. [The control](opening_control.py) traces each digit from its physical slot, recomputes the coefficients by logarithmic differentiation and checks all top intervals. A small-field test counts signed difference tuples and verifies the two-word weighted bound with both independent and coincident positions. [The two](opening.log) [logs](opening_control.log) record the results. The Fourier, conditioning and comparison arguments are written proofs.
