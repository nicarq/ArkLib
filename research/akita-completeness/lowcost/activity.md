# One or more active slots at L1

Use the [corrected schedule](../reference/model.py), including the six-slot radix-eight L0 response. In L1 column $j\in[0,256)$ put
$$
 h_j=\#\{r\in[65,110):0\le v=256r+j-16768<11264,\
                       M_{\lfloor v/11\rfloor,:}\ne0\}.
$$
This counts active T0 slots in that column. Include both boundary rows 65 and 109 at the columns that read them. Each of the 44 candidates reads a distinct root row. Its mask multiplies just this slot for this column. Each active image is marginally uniform by [shortness](../retained/argument.md).

Consider a label of the low digit cell modulo 16 with at least one coefficient indivisible by eight. Divide the coefficients by their largest common power of two $2^s$ with $s\le2$, and put $d=3-s$. The cell has 128 consecutive positions, starting at a multiple of 128, at stride 16 in the convolution. It has eight taps per lane. Choose a lane with an odd normalized coefficient. Averaging the independent signs on a mask support gives a product of absolute cosines with arguments $\pi a/2^d$, where $a$ is the normalized phase at the given shift. For fixed setup data bound all other mask contributions by one. Average over the supports before using the marginal law of a single image.

An active T0 slot reads eight 256-word planes $8j'+t$, $0\le t<8$ of that image with $j'$ its slot index. Divide by eleven for the word group and digit. There are at most two groups and at most one top plane. Enlarge their raw words to the complete centered 32-bit grid at cost $\rho=(2^{32}/q)^{512}$. Lower radix-eight digits are independent uniform. Given them, top digits of distinct words are independent uniform on four consecutive values contained in $[-4,4]$. The top plane in the chosen lane occupies a 16-position interval.

## Using $h$ slots

Among shifts 0 through 120, remove all shifts whose eight taps touch the top interval. At most 23 are removed. Retain 98 shifts. Their phase indices are jointly uniform modulo $2^d$ on the grid. Indeed, on reversing the orientation if needed the first odd tap can be translated to zero, and all the other odd taps lie within the next seven positions. Thus shifts 0 through 120 have a triangular minor with unit diagonal modulo two. The corresponding minor for the retained shifts remains a unit modulo $2^d$. Fixing other lanes only adds offsets. The retained forms use no top digits. Do not condition the lower digits on the top values.

Apply the [colex support inequality](../powers/argument.md) at fixed inputs. It gives $\exp(-.245\sum (1-|\cos(\pi a/2^d)|))$ for the 98 shifts. Use Hölder over the $h$ retained slots, then the marginal grid on each. The raw bound is
$$
 \rho\left[\max_{1\le d\le3}2^{-d}\sum_{a=0}^{2^d-1}
   \exp(-.245h(1-|\cos(\pi a/2^d)|))\right]^{98}.
$$
This uses no independence across slots. [The replay](singlelow.py) bounds the exponentials upwards using a positive Taylor sum for the reciprocal.

## A bound using just one slot

Trim the eight taps until the first and last are nonzero modulo $2^d$. Let $I$ be the top interval or designate any 16-position plane if there is no top. Conditional on the other lanes and the lower digits outside $I$, the entries in $I$ are independent with at least four consecutive equiprobable values. For any phase offset and nonzero leading coefficient, the mean absolute cosine over four such values is at most .9, also valid for eight values. Check the eight offsets and seven nonzero multipliers against the upper bounds
$$
 (1,.925,.708,.383,0,.383,.708,.925)
$$
at multiples of $\pi/8$. The smaller moduli are included.

Index the 128 shifts by the position hit by the first nonzero tap. Starting from the beginning of $I$, integrate its 16 sites in order. A selected shift starting there contributes at most .9, regardless of later values. Later starts there never hit a previous site since the span is at most seven. Retain 105 shifts whose entire eight consecutive positions avoid $I$. Drop the remaining seven factors. The 105 normalized forms are jointly uniform on the lower digits by the same triangular-minor argument after cutting at the boundary of $I$. Each retained absolute cosine averages to at most .63. The earlier top integration permits this final average even when the top laws depend on lower digits.

For a fixed support take only its selected factors from seven ones, sixteen .9's and 105 copies of .63. Sorting these factors in decreasing order maximizes the mean product over the first $2^{98}$ colex supports. For an inverted pair, every support using just the higher index maps by exchange into one using just the lower. Paired supports cancel the change and unmatched supports can only increase it. Use elementary symmetric sums on the colex layers and multiply by $\rho$.

Use the lesser of these two raw bounds. In the code both auxiliary upper bounds include $T=251/250$, which cancels in the division in `bias`. The [independent control](source_controls.py) tests every colex prefix and permutation on six sites, all 2,040 lane and top patterns, and the shift limit where 121 shifts work and 122 can fail. The pure parity case uses the [separate binary comparison](low_charge.md#l1-marginal).
