# How much randomness survives the carries

## A test on one input word

Write $q=2^{32}-99$, $F=\mathbb F_q$, $m=(q-1)/2$. A uniform $x\in F$ has a unique centered representative in $[-m,m]$. Let $D_\ell(y)$ be digit $\ell$ of the centered representative of $y$ in balanced radix eight, starting at the low end. Eleven digits in $[-4,3]$ suffice. Fix distinct nonzero integer weights $a_1,\ldots,a_k$ modulo $q$. Define
$$
 \beta(a)=\max_{\lambda\in F^k\setminus\{0\},\ t\in F^{11}}
 \Pr_x\left[\left(\sum_i\lambda_i D_\ell(a_i x)\right)_{\ell=0}^{10}=t\right].
$$
The target may depend on data independent of the current word. It specifies the entire vector of eleven values. The digits of a single word can be strongly dependent.

[Exact finite counts](words.log) give $\beta<59/100$ for $(-4,-3,-2,-1,1,2,3,4)$ and $\beta<18/25$ for each of the seven listed sets. A subset inherits the bound by extending the test with zero weights. Permutation is harmless and multiplying the whole weight vector by a common nonzero field element is a bijective change of the uniform input. When an input has repeated or zero coordinates, take a projection to distinct nonzero coordinates first. The bound applies to that projection. Applying it to the full vector can fail with probability one.

## From the balanced digits to floor functions

If $\lambda\cdot a\ne0$, recombination using all eleven powers $8^\ell$ determines $x$ uniquely. Assume $\lambda\cdot a=0$. First partition the centered interval at every change of the integer wrap vector
$$
       w_i=\left\lfloor (a_i x+m)/q \right\rfloor.
$$
On one such interval put $y_i=a_i x-qw_i$. For a prefix length $n\in\{2,4,6,8\}$ set $L=8^n$, $r=x\bmod L$ with $0\le r<L$, and $h=4(L-1)/7$. The low $n$ balanced digits represent the unique residue in $[-h,L-1-h]$. Thus
$$
     \sum_{\ell<n} 8^\ell D_\ell(y_i)=a_i r-qw_i-L c_i(r),
     \qquad
     c_i(r)=\left\lfloor (a_i r-qw_i+h)/L\right\rfloor .
$$
Taking the specified combination in $F$ kills both the $a_i r$ term and the wrap multiple of $q$. Consequently $\lambda\cdot c(r)$ must equal a prescribed scalar at this level. The division is legitimate because $q$ is odd. See [affineCarry](QuotientChecks.lean). We permit a different scalar at each level and use the full eleven-digit event only as a necessary condition for these prefix tests.

## A finite minimum over all field tests

On $[0,L)$ the floor vector $c$ is constant on finitely many integer intervals. Fix the preceding residue modulo $R=8^{n-2}$. Of its 64 lifts, an interval $I$ contains at least $b_I=\lfloor |I|/R\rfloor$. This lower bound is independent of the residue. Using it only for the **excluded** lifts keeps the direction of the inequality correct.

Form rows $(c(I),1)$ of weight $b_I$ and a compulsory row $(a,0)$. If an affine test holds on a set of intervals, their rows and the compulsory row annihilate a common nonzero column $(\lambda,-t_n)$. Their rank is strictly below $k+1$. Let $d$ be the minimum weight that must be removed so that the retained rows have rank below $k+1$. Every nonzero test misses at least $d$ lifts, even if the earlier digits were chosen to favor that test.

[minimum_miss](words.py) computes $d$ by branching on inclusion of each independent row, maintaining an echelon basis over $F$. Rows already in the retained span cost nothing to keep. Branches reaching full rank or already paying at least the best known deletion cost cannot improve the minimum. Zero-weight rows may all be deleted. The [independent control](controls.py) compares this recursion with direct enumeration of every normal over four small fields.

For a fixed wrap interval $I_0$, multiply the four bounds $64-d_n$ on the number of continuations of each preceding prefix. Each final residue modulo $8^8$ has at most $\lceil |I_0|/8^8\rceil$ representatives in $I_0$. Counting all residues first and intersecting with the interval only at the end gives
$$
 \beta(a)\le\frac1q\max\left(1,
 \sum_{I_0}\min\left(|I_0|,\left\lceil |I_0|/8^8\right\rceil
       \prod_{n=2,4,6,8}(64-d_n(I_0))\right)\right).
$$
Here the product ranges over the four even lengths. There is no assumption of independence conditional on a wrap. For the eight signed weights the nine wrap intervals give a total of at most $2{,}529{,}924{,}096$ possible words per test out of $4{,}294{,}967{,}197$. [The log](words.log) records the integer contributions and six further weight patterns. The computation bounds the largest probability by counting admissible prefixes.

## One big image supplies eight independent chunks

Take one big image $X$ uniform in the 2,048-dimensional coefficient space. Its eight chunks have independent words $x_{c,u}$ for $0\le c<8$, $0\le u<256$. For a formal variable $Z$ define the polynomial column for chunk $c$, plane $\ell$ by
$$
           P_{c,\ell}(Z)=
          \left(\sum_{u=0}^{255} D_\ell(a_i x_{c,u}) Z^u\right)_{i=1}^k .
$$
We need the rank of these columns over the rational function field $F(Z)$. This rank suffices for independence of polynomial shifts. It does not assert that every output of degree at most 510 can be realized.

Start with the span of the constant column $a$, whose dimension is one. Expose the chunks in order. Whenever the preceding span is proper, choose a nonzero polynomial row $f$ annihilating it by clearing denominators in a rational normal. Divide out the largest common power of $Z$, so $\lambda=f(0)\ne0$. The choice uses only preceding chunks. Failure to increase the rank at this step implies $fP_{c,\ell}=0$ for all eleven planes.

At degree $u$ these equations prescribe the eleven values $\sum_i\lambda_i D_\ell(a_i x_{c,u})$ from the earlier words in this chunk. Conditional on those words the current input is uniform. The bound per chunk is $\beta^{256}$. [firstCoefficient, leadingTest, forcedWords and annihilatedChunk](QuotientChecks.lean) check the coefficient identity and count all acceptable strings by encoding each word by its index in a fiber. The fiber bound is an explicit hypothesis of the Lean theorem.

Since $k\le8$, fewer than $k$ independent directions after eight chunks implies a missed increase at a step with proper span. A union over the eight steps costs at most $8\beta^{256}$. There is no union over all polynomial normals. One fixed normal on each preceding history suffices. At $\beta<18/25$ the loss is below $2^{-118}$, and for the signed weights below $2^{-191}$. See [the rational comparisons](estimates.log). The possibly overlapping event supplying the full raw direction is charged separately on the same original setup.

This last argument also works for independent identically placed word vectors whose coordinates are dependent within the vector, whenever their digit test has the stated bound for every nonzero normal. For example, the [earlier pair argument](../coupled/pairs.md#one-linear-test-on-one-word) at affine dimension zero gives $\beta\le (2^{32}/q)^2(7/8)^{10}$ when its direction and offset conditions hold. It can start from the zero space to give $k$ polynomial directions. That variant needs no full raw direction. A hidden common offset still has to satisfy the earlier hypotheses.
