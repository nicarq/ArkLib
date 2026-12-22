# A conditional obstruction with the actual shared mask law

This calculation tests a different relaxation from [the scalar comparison](comparison.md). It keeps the **raw L2 colex law, all signs, negacyclic turns, physical pack and simultaneous low and middle carries** on a constructed digit array. It permits arbitrary radix-16 input planes before packing. It omits the generation of those planes by setup and the earlier sampler, the generation of the image array and the guard restrictions. In particular it does not satisfy the reached low mean bound of [result.md](README.md). This is neither a feasible history nor a lower bound on honest failure.

## Constant packed inputs

In each of the first twelve blocks give each of the 1024 locations the same 128 logical values. Take 4 at all indices at least 64 and at the multiples of four, and 0 elsewhere. The packing map of law/prefix.hpp gives 128 copies of 4, checked by [packed/check.py](packed/check.py). Use zero elsewhere. Every channel has U=24576. Sort the 372 selected sites of these twelve independent supports by shift, breaking ties by block. The signs in the resulting order are independent fair coins even conditional on every support. Let $S_t$ be their signed partial sum through t sites. At coefficient i, write $N_i$ for the number of selected shifts at most i. Then all 1024 channels have the same
$$
 z_i=4(2S_{N_i}-S_{372}).
$$
Writing $d(x)=((x+8)\bmod16)-8$ and $f(x)=d(x)^2+d((x-d(x))/16)^2$, each channel has low-plus-middle energy
$$
 X=\sum_{i=0}^{127}(2-1_{4\mid i}) f(z_i)\in[0,28672].
$$
Each physical column therefore contains $2X$ from these two components alone. Each scalar low digit is 0 or −8 with equal probability by parity of the sign count, so the mean low energy of one channel is 7168.

## Averaging positions while keeping signs

For one block use the 30 complete colex layers. With k free selections from n sites, m of these sites at most i, and b forced selections at most i, the count for $N_i=s+b$ is $\binom ms\binom{n-m}{k-s}$. Sum across layers. [weights.py](packed/weights.py) takes the twelfth convolution power and obtains
$$
 W_t=\sum_i(2-1_{4\mid i})\Pr[N_i=t].
$$
The denominator is $2^{1176}$. All weights are nonnegative and their sum is 224. With signs in sorted order fixed, the conditional mean of X is exactly $\sum_t W_t f(4(2S_t-S_{372}))$. This identity uses no independence among the $N_i$.

[walk.cpp](packed/walk.cpp) rounds each weight down to $10^{-8}$ and its contribution down to an even integer. For each final positive-sign count c between 160 and 212 inclusive it counts paths by the current positive count h and the rounded cumulative energy e. At time t the current sign sum is $2h-t$ and the final sum is $2c-372$. Append each of the two sign choices once and add the new energy. Time zero uses the empty path. Keep the feasible range $\max(0,t-372+c)\le h\le\min(t,c)$. Traverse h in decreasing order for in-place updates. Once t exceeds 120, divide each combined count by two, rounding down. By induction the stored count is at most its actual count divided by $2^{(t-120)_+}$. No count before a division exceeds $2^{121}$. All stored final counts divided by $2^{120}$ give lower masses, even after discarding the other end counts. All rounded energies lie between zero and $128\sum_t W_t=28672$.

[audit.py](packed/audit.py) independently checks the retained path mass against the sum of the 53 exact binomial coefficients and the rounded energy mean against its direct binomial value. The total loss from downward mass rounding is below 10⁻²³. The direct per-channel mean low plus middle is between 11017.333897 and 11017.333898.

For $x_0=13361$ and these stored counts $n_e$, conditional Jensen yields the exact lower estimate
$$
 \Pr[X>x_0]\ge \frac{\mathbb E(X-x_0)_+}{28672-x_0}
 \ge \frac{\sum_e n_e(e-x_0)_+}{2^{120}(28672-x_0)}
 \ge .004647707 .
$$
This first inequality concerns this particular constructed array with the original raw mask law. It requires no assumptions about images.

## A fee on the relaxed array

For a numerical comparison alone set all pass flags true, every image energy to 4816 with both halves equal, and use the ordinary no-merge and no-zero-branch centering assignment of pooledcost/capped/comparison.md. Such half energies have positive reference digit counts. This assignment makes no claim that the images are outputs of the array above. Omit the nonnegative high, bit and opening energies for the lower bound.

The original pooled allowance is $V=487061723360$. Set $a=3V/5$. With 352 five-image columns and 160 four-image columns, [check.py](packed/check.py) verifies on all integers $0\le x\le28672$ that
$$
 \left(\min\left(S,\sum_{m=4,5}n_m\operatorname{level}
     [\lceil(m\cdot4816+2x)/50\rceil]\right)-a\right)_+
 \ge (S-a)\frac{(x-x_0)_+}{28672-x_0}.
$$
The projected hinge therefore gives a raw proposal mean at least 1021393904. The mean less credit is at least 300542554. Every centered comparison value at this assignment is between −40000000 and zero by the reference means independently recomputed in [comparison/check.log](comparison/check.log). Thus $-1\le x_D\le0$ and the multiplier before division by g and multiplication by gamma is at least one half. The fee in this relaxation is at least **.000733049**. The [exact log](packed/check.log) is reproduced by running bash replay.sh inside packed.

Consequently a universal argument operating on arbitrary packed inputs, even with exact shared L2 mask averages and this fixed numerical image assignment, cannot establish the desired fee. The additional setup information is essential to this deduction. The different scalar comparison tests include mean and tail restrictions which this particular array omits.
