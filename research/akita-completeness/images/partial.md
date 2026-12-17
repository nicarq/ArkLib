# Partial openings at a shared endpoint

Consider the ideal one-draw experiment in [the main note](argument.md). All indices start at zero. Write $q=2^{32}-99$, $K=\mathbb F_{q^4}$, $Q=q^4$, $R=\mathbb F_q[X]/(X^{128}+1)$. We use the **field** $K$ embedded as the fixed subfield of $R$, with basis $1,X^{16j}-X^{128-16j}$ for $1\le j\le3$. The two banks of shifts $t,t+64$ for $0\le t<16$ give the $K$-linear isomorphism $\psi:K^{32}\to R$ in [equations (21)–(22)](../refs/akita.pdf#page=23) and the [pinned implementation](../independent/sources/akita-types/src/field_reduction.rs#L185).

Use [equations (65)–(66)](../refs/akita.pdf#page=42). The 12 S3 rows have 512 positions, padded with zero. For each row the partial is
$$
 e_i=\sum_{x\in\{0,1\}^9}\lambda_x S_{3,i}[x],\qquad
 \lambda_x=\prod_{j:x_j=1}\rho_j\prod_{j:x_j=0}(1-\rho_j).
$$
The nine position coordinates are independent uniform elements of $K$ at fresh labels before tests. All rows use the **same** endpoint. This is the direct evaluation-trace route with independent ideal tensor coins. We do not deduce this law from a deterministic hash or after conditioning on success.

## What holds for every legal input

Each of the 128 physical coefficients in one partial is a fixed $\mathbb F_q$-linear functional $L$ applied to a vector-valued multilinear polynomial in $\rho$. Expand it in monomials, with vector coefficients $v_A$. For every $A$, $L(zv_A)=\mathrm{Tr}_{K/\mathbb F_q}(b_A z)$ for a unique $b_A$ by nondegeneracy of the finite-field trace. If all nonconstant $b_A$ vanish, the answer is constant. Evaluating at a Boolean vertex gives a physical coefficient in $[-16,16]$. Its digit energy is at most 256 under the balanced convention, except that **+16** is represented by $(-16,1)$ and costs 257. Both are below the uniform allowance below.

Otherwise choose a variable in a nonconstant monomial with $b_A\ne0$. The coefficient inside the trace on that variable is a nonzero polynomial of degree at most eight in the other variables. Its vanishing probability is at most $8/Q$ by the polynomial zero bound. Off this event the scalar is exactly uniform upon drawing the last variable. This is a one-scalar argument. The variable may differ between scalars.

A uniform scalar has at most four centered lifts per residue modulo $32^6$. Its first six balanced digit squares have mean sum at most $(2^{32}/q)6(171/2)$, and the final digit costs at most four. The worst-case sum is $1540=6\cdot256+4$. The repeated weights $1,2,2,2$ sum to 224 per ring polynomial by [the packing identity](../extension/notes.md). Thus
$$
 \mathbb E_\rho[P\mid S_3]\le 12\cdot224\left[(2^{32}/q)513+4+8\cdot1540/Q\right]
 <1,389,697 .
$$
This calculation alone gives no small upper tail. It is for each fixed S3 before endpoint selection. The selected subexpectation retains the same upper bound by dropping later gates, without normalization.

## Why a separate uniform tail can fail

Take a synthetic S3 with arbitrary fresh row 9 and eleven equal rows supported at column 0. There put $\sum_{t=0}^{15}X^t$, with all higher-bank coordinates zero. These values respect the entry bounds and padding. The eleven partials equal $\lambda_0\sum X^t$. If the first eight factors in $\lambda_0$ are nonzero, its last factor makes it uniform on $K$. Require each of its four basis coordinates to have six digits chosen independently from $\{\pm11,\ldots,\pm15\}$ and top digit zero. All choices are distinct centered representatives since $15\sum_{j<6}32^j<q/2$. Negation preserves digit magnitudes here. The physical coefficient array has seven nonzero groups of 16, each of weight 28. Consequently
$$
 \Pr[P\ge11\cdot7\cdot28\cdot6\cdot121=1,565,256]
 \ \ge ((Q-1)/Q)^8\,10^{24}/Q > 2^{-49}.
$$
The number exceeds even the 1,550,848 allowance of the earlier [one-group test](../single/admission.md). This example concerns an intermediate array. It has no established honest root or recursive digit provenance. It does not show high total energy, failure of the protocol or an impossibility for honest roots. It rules out inferring that separate tail just from entry bounds, padding and one other fresh row.

## A mixing lemma with distinct input laws

A lane is one logical $K$ coordinate of a row before $\psi$. Fix earlier labels and generate lanes in a specified order before drawing $\rho$. Given all earlier lanes, suppose the current one has independent entries $X_x$ on a $d$-dimensional coordinate face of the cube, with collision probabilities at most $2^{-a}$ each. All other entries are fixed given this past. Laws can differ across entries and depend on the past. Known translations have no effect. A completely zero row can be skipped. The condition concerns a reference law dominating the actual submeasure, with any density loss paid once, not one loss per lane.

Fix a nontrivial additive character $\chi$ of $K$. For given past and endpoint let $D$ be the sum over $t\in K^*$ of the absolute values of the Fourier coefficients of this partial lane. Translation drops out. If $D\le\epsilon=1/512$, inversion bounds every point mass by $(1+\epsilon)/Q$.

First suppose no free axis has $\rho_j\in\{0,1\}$ and no fixed-axis multiplier vanishes. All weights on the face have a common nonzero factor times products of ratios $r_j=\rho_j/(1-\rho_j)$. Reindex $t$ to remove the common factor. Set $g_x(t)=\mathbb E\chi(tX_x)$, $f_x(t)=|g_x(t)|^2$. Split on one free axis. At each $t$, twice the product of the absolute half-products is at most the sum of their squares. In each sum reindex the top ratio separately. Thus $D$ is bounded by the average of two sums of products of $f_x$ on $(d-1)$-faces. This works even if the faces have different laws.

Each $f$ takes real values in $[0,1]$ and is the characteristic function of a difference. Its mean over $K^*$ is $(Q\Pr[X=X']-1)/(Q-1)\le2^{-a}$. Products of dilations preserve both properties by taking independent auxiliary copies. At each remaining axis condition on lower ratios and combine child functions $f,g$ as $f(t)g(rt)$. Temporarily use independent uniform ratios on $K^*$. Write $A,B$ for the child means and $Z$ for the new mean. Then
$$
 0\le Z\le\min(A,B)\le h=\sqrt{AB},\qquad
 \mathbb E_r Z=AB,\qquad
 \mathrm{Var}_r Z\le\frac{Q}{(Q-1)^2}\min(A,B)\le 2^{-127}h .
$$

Indeed for each nontrivial multiplicative character $\eta$, the normalized multiplicative Fourier coefficient of an additive characteristic function is at most $\sqrt Q/(Q-1)$ in magnitude. For a point mass at zero the nontrivial sum is zero. For a nonzero point rescale to one. Squaring the magnitude of the unnormalized Gauss sum and writing $t=su$ gives inner sum $Q-1$ at $s=1$ and $-1$ otherwise. Summing against $\eta(s)$ gives $Q$. Average over point masses by the triangle inequality. Multiplicative Parseval on the correlation defining $Z$ now bounds its variance by this squared coefficient bound times the mean square of the other child. Since $f^2\le f$ and $g^2\le g$, either child can be used.

For $k\ge2$ expand at $AB$ on $[0,h]$ using [the centered power inequality](Images.lean). The linear term averages to zero, giving
$$
 \mathbb E_r Z^k\le (AB)^k+\binom{k}{2}2^{-127}(AB)^{(k-1)/2}.
$$
Average over the shared earlier ratios using Cauchy–Schwarz on the two child powers. No independence between children is needed. An upper bound on the $k$th moment after $j$ ratios is
$$
 M_{0,k}=2^{-ak},\quad M_{j,1}=M_{j-1,2},\quad
 M_{j,k}=M_{j-1,2k}+\binom{k}{2}2^{-127}M_{j-1,k-1}.
$$
The actual nondegenerate ratios omit $-1$. Charge the density ratio once per remaining axis, regardless of how many children use it. Hence the conditional mean of $D$ is at most
$$
 L(a,d)=(Q-1)((Q-1)/(Q-2))^{d-1}M_{d-1,1}.
$$
One degenerate free axis selects a subface. Charge two or more directly. A zero fixed-axis multiplier costs at most $(9-d)/Q$. Markov gives a failure bound for $D>\epsilon$ of
$$
 L(a,d)/\epsilon+(2d/Q)\min(1,L(a,d-1)/\epsilon)+
 \binom d2(2/Q)^2+(9-d)/Q .
$$

The [rational results](mixing.json) give less than $2^{-243}$ for all 32 lanes of one $(9,16)$ row, $2^{-204}$ for up to 384 lanes of type $(9,6)$ and $2^{-112}$ for 32 lanes of type $(6,16)$. These use a union bound with the shared endpoint. For fixed endpoint restrict to the passing test **before** each current draw. A backward induction on the remaining lanes bounds the expectation of any nonnegative function of the outputs on passing paths by its uniform expectation times $(1+\epsilon)^N$. The induction is uniform over each earlier input history, including ones giving the same past outputs. There is no division by the passing probability. For $N\le384$ this factor is below $9/4$. With a prior density bound of two the total is below five. For every pre-endpoint history the same bound on exceptional endpoint mass holds because each test is a function of the endpoint and that history. This last point is used for the padded row in [the joint calculation](argument.md).
