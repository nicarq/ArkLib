# Reusing randomness from the previous response

## What we need

In the [L3 calculation](../shiftprice/joint.md#charging-an-exhausted-search), each column $j$ uses the carried middle digit of a prospective L2 response at $r=171(j-1)\bmod512$. The two physical cells in block $b$ are at $1024b+r$ and $1024b+r+512$. The 30 blocks use independent L2 masks. Each mask acts on both sides and on all 128 output coordinates. All expectations here keep that sharing.

Let $M$ denote the middle energy minus 9,632 in this calculation, as distinct from the root matrix in [the rank proof](ranks.md). Write $\mathbb E_2$ for the expectation over a whole fresh L2 proposal, including failed proposals. We need second norms over earlier histories of $\mathbb E_2 M^n$ for $n=1,2,4$. These are unnormalized norms restricted to the histories reaching L2 and passing the local tests. We do not need moments conditional on a fixed subset of L2 signs.

## Selecting the image cells

For $15808\le p<29696$ a physical cell at $p$ uses a single T1 product from row $\lfloor(p-15808)/128\rfloor$. It reads one balanced radix-16 digit on each of 128 distinct field words, then applies the [packing rule](../law/prefix.hpp#L32). Retain the following cells in the middle calculation.

* For $r<192$ use blocks 20 through 22 in full.
* Otherwise use the second side of block 19, all of blocks 20 and 21, and the first side of block 22.
* Always use both sides of blocks 24 through 28.

The [five layouts](geometry.log) use six early rows in 34 through 57 and ten late rows in 68 through 108. Any unused halves of paired blocks come from rows 30 through 32 and 58 through 60. Fix T0 and the L0 coins. The [early and late tests](ranks.md#what-is-needed-from-the-early-rows) make the selected sixteen products jointly uniform even after fixing those unused halves. Indeed they remain independent modulo the unused rows in both fields, and the first 256 addresses are free by tail repair. This comparison precedes the B0, B1 and other setup observations. It applies to the nonnegative Fourier envelope after discarding all unused blocks.

## Which response cells are available

For a front cell at $p<12288$ write $p=48c+16d+s$. The 128 logical inputs come from plane $d$ of response column $c$, starting at coefficient $128s$. The [assembly](../moving/history.hpp#L143) places the setup-dependent nonlinear suffix of row 109 in columns $[128,195)$. Discard a block if **either** column is in that interval. On all other columns the L1 response before packing depends on the T0 images, the root response, the opening and the L1 masks. It reads no extra setup entry.

Use blocks 0 through 11 with one low side $d=0$. Keep equally many low sides of each orientation, in increasing block order. This gives two on each side at 96 positions and three on each side at the other 416. The mate of a chosen low cell can have any fixed value. The following comparison justifies holding it fixed while estimating the selected low side.

## Why a low cell is nearly uniform

For each selected $c$ choose eleven rows $66\le x\le108$ as in the [native digit order](../shiftprice/earlier.md#from-raw-t0-images-to-16-consecutive-outputs). Write
$$
 256x+c-16768=11i+u,\qquad 8u=11g+d_0.
$$
Choose $d_0\le2$. The slot then consists of eight consecutive **lower** radix-eight planes of a single group of 256 raw T0 words in image $i$. Each of the eleven slots has 2,048 logical digits. The chosen indices satisfy $i\le1012$. Their images are free by the [table construction](ranks.md#a-family-of-fixed-tables).

At fixed $r$, all retained front columns including mates are at cyclic distance at least ten. One group of eleven native layers can meet slots at distance at most two. In particular its other digits cannot enter another retained response column. Distinct occurrences of the same column in different rows are 256 slots apart. Both [the selection](geometry.py) and [a reverse scan of the 11 native digits](controls.py) check these facts. Freeze everything in T0 except the selected 256-word groups. All mate cells are now fixed. There are at most $6\cdot11$ free groups.

The uniform $q$-word law on the lower ten balanced digits has density at most $2^{32}/q$ against independent uniform radix-eight digits, by counting the at most four completions of a residue modulo $2^{30}$. Use this once per varied word. Only the eight selected digits of each word matter. L1 convolution has stride 16, so a logical cell consists of 16 independent lanes on the comparison grid. Each lane uses eight consecutive outputs of length-128 negacyclic convolutions. Its target law is uniform on $(\mathbb Z/16)^8$. The fixed offset from all other inputs causes no problem. Integer responses have magnitude at most $110\cdot31\cdot4<q/2$, so this reduction uses the true low digit.

### A distance test on the actual masks

An L1 mask has 31 signed unit coefficients and 98 uniform bits for its [colex support](../refs/stream.rs#L10). Reduce the mask modulo two, obtaining a length-128 binary polynomial $C$. Require that for every nonzero polynomial $f$ of degree at most seven, the cyclic product $f C$ has Hamming weight at least eight. Reversal and rotation preserve this test, by reversing the length-eight filter as well. Negacyclic signs disappear modulo two.

For a fixed $f$ the kernel has at most $2^7$ elements. The degree-$d$ recurrence determines the input from a prescribed product and the first $d$ bits using the equations without wrap. See [forwardRecovery and shortImages](ZeroRows.lean). [Binary elimination](controls.log) gives the kernel dimension for each of the 255 filters. There are $\sum_{i=0}^7\binom{128}i=100224990433$ possible low-weight products. Union over all filters and 43 L1 rows costs at most
$$
 43\cdot255\cdot2^7\cdot100224990433/2^{98}<2^{-41}.
$$
The actual colex law is a subset of the length-128 strings, and the count uses its own denominator. The consecutive support of length 31 is valid and fails at $f=1+X$, so the exception cannot simply be discarded.

### Fourier inversion for one lane

Fix the masks on the good event. For any nonzero frequency vector modulo 16, divide its integer representatives by their largest common power of two and reduce modulo two. The resulting eight-bit vector is nonzero. The transpose of each convolution maps it to a shift of one of the tested products. At least eight input coefficients therefore have a nonzero frequency modulo 16 for each of the eleven independent slots. Altogether at least 88 independent uniform radix-eight digits have nonconstant phases.

A uniform digit on eight consecutive integers has Fourier coefficient of magnitude at most $13/20$ at a nonzero frequency modulo 16. The geometric sum has numerator bounded by two and denominator at least $2\sin(\pi/16)>5/13$. The half-angle identity gives $\sin^2(\pi/16)=(2-\sqrt{2+\sqrt 2})/4>(5/26)^2$. See [shortDigit, intervalSum and shiftedCharacter](ZeroRows.lean).

Multiplication of independent factors bounds each nonconstant coefficient by $(13/20)^{88}$. Fourier inversion bounds every lane atom by
$$
 16^{-8}(1+16^8(13/20)^{88})<16^{-8}(1+2^{-22}).
$$
The character orthogonality used here is the product of the eight ordinary sums over residues modulo 16. The [Lean lemmas independentFactors, spectrumBound and pointBound](ZeroRows.lean) prove the product and counting steps given their factor and orthogonality hypotheses.

Apply this on up to 96 lanes. The 16 T1 cells add $16\cdot128$ words to the grid comparison. With $N=66\cdot256+16\cdot128=18944$ the total cost in a **second norm** is at most
$$
 \left[\frac{251}{250}\frac{2^{32}}{2^{32}-99N}
 (1+16^8(13/20)^{88})^{96}\right]^{1/2}<1.003.
$$
The first factor restores [first-passing selection](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2). The second uses Bernoulli's inequality. [Exact checks](bounds.py) verify these constants.

The order matters. First remove later stops from the nonnegative comparison. At fixed T0 the T1 rank test gives a uniform projection with a bound independent of mate offsets. Then drop its success restriction before comparing the T0 groups. Never assert that T0 retains a product law after observation of T1 or after acceptance.

## Combining two single sides

Apply the [carried Fourier expansion](../shiftprice/modes.md#equal-output-indices-and-frequency-buckets) with the same signed supports, carry and parity convention. For $m$ distinct labelled output indices leave out entire blocks by bounding their factors by one. For a retained block with only one uniform side, the other side translates the phase at each shift. The [site bound](../shiftprice/modes.md#a-site-estimate-for-every-nonzero-frequency) already maximizes over this offset. On the comparison grid each independent input digit enters at most $2m$ site factors. Hence the second norm uses the site parameter $4m\cdot0.245$.

For frequencies 1 through 3 split the labelled positions between the two sides. The same rate per squared label must hold for either sublist at the **original** $m$. The [checker](price.py) verifies all 1,693 nonempty sublist and packing cases. The weight per squared label remains at least 53.35. Add the two losses for a pair of opposite orientations. For a frequency between 4 and 60 use the side containing that label alone. If all large labels are 61 through 63, an odd total count guarantees an odd count on some side. For an even total use any side containing such a label, discarding up to 32 shifts per other such label as in the original proof. These estimates allow the two sides to come from distinct blocks with independent masks. No pair of coefficients within one block gets separate masks.

Thus the image cells supply eight full losses. The front cells supply another two or three. The [moment calculation](price.log) uses these rates and the factor 1.003 on the nonconstant terms. It bounds the **signed inner moment** in second norm, extended by zero outside the good histories.

| Loss count | Positions | First | Second | Fourth |
|---:|---:|---:|---:|---:|
| 10 | 96 | 405 | 530,703 | 945,035,447,019 |
| 11 | 416 | 290 | 428,827 | 596,957,257,046 |
