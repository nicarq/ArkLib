# Three lifts before exposing the target

Work at the fixed honest request and z of `reverse/README.md`. Use the uniform affine tape given z, **before** exposing the output multipliers. A lift of a product is an additive section of that product into the tape directions at z. Take three lifts of the same product. For an interior require whole-product lifts, linear on the two big components separately. For an endpoint require a lift of its retained half using a single big component and linear on that component. The component may differ among the three endpoint lifts.

Require that each other product moves on **at most one** lift. For example, partition other products into three sets. For each set require the target to be free after holding the products outside the set, excluding the target. For an interior use both signs, for an endpoint at least one. Taking a linear section gives the required lift. Empty sets are allowed. These tests use only the pre-exposure directions.

This gives a comparison at every remaining rank. On the nonconstant case below the absolute bias of each character is below $2^{-100}$ for both active small factors and $2^{-50}$ for one active factor. The constant-multiplier case has a mean bias below $2^{-800}$. The same `frequencies/prices.log` and `factor.md` allowances as in `interior_projection.md` apply.

## Differentiate the actual shared-tape phase

Write the character phase as a sum over products and slots of
$$
                    C_\ell(Y_i)\cdot U_\ell,
$$
where $C_\ell$ is the small multiplication pullback with the actual packing of eight hexadecimal planes in a 256-word slot. The tape entries $U_\ell$ are linear up to translation. For three additive shift maps $s_1,s_2,s_3$ into the affine fiber direction, the eighth power of the bias is bounded by the character average of the three successive differences of the phase, with independent uniform shift parameters. This is the directional Cauchy–Schwarz inequality of `faces/README.md`. One may also prove it by averaging a single shift, applying Cauchy–Schwarz, expanding the square, and iterating with Jensen. For any other product, two lifts keep its digits fixed. Two differences in those directions kill its entire term because the multiplier is affine. Differences commute.

If all three lifts keep all target multipliers fixed, the only remaining term is the ordinary target digit phase with three unrestricted target differences. The target is uniform even on a coset of the sum of the lifted subspaces. Use the third moment of `faces/README.md`, including the matched-pair calculation there. On each chosen test the bound after taking the power reads only the original target multipliers. Drop the indicator after that step. Its ordinary tape expectation is at most $B_3^{1024}$, with $B_3$ from `interiors/cubes.md`. Even summing nine target choices before taking the eighth root gives less than $2^{-800}$.

Otherwise choose a target slot whose multiplier varies on a lift. Use that lift last. Take T to be the 256 words of the slot when both small factors are active. With just one active small factor take one side of the 128 disjoint pairs in `cube_forward.md`. Write $N=|T|$. Restrict the first two lifts to arbitrary target shifts on T only. Restrict the last lift to arbitrary target shifts on the complement of T. The other-product condition persists. The target words off T have fixed digits on the first two shifts and therefore disappear as well. In the selected term take the last difference first. It preserves the digits on T and replaces the tape multiplier with its change. The other two differences now give exactly the second digit difference on T paired with this change.

Let $V$ denote the vector of the N independent second digit differences, each an eight-vector, and let $C(V)$ be its packed pullback, using zeros on the other words. Write M for the linear change in the slot multiplier under the entire last lift, before restricting it to the complement. Orthogonality on the last shift gives the eighth-power bound
$$
                  \Pr[M^*C(V)\text{ is supported on T}].                 \tag{1}
$$
In particular no independence between an output multiplier and the target digits was used.

For an interior M is multiplication by a nonzero big ring element. With both signs active this map is invertible. The map C on the selected variables is injective over the prime field. For one small factor the input included just one side of each pair, so this follows from the same invertible three-coordinate change used in `frequency/argument.md`. Thus (1) restricts V to a subspace of dimension at most N. With only one big sign active in M, a vector in the image of $M^*$ supported inside one half must vanish. The corresponding big projection of C determines V by shortness, so (1) requires V zero.

For an endpoint M is a nonzero multiplication map on its chosen sign followed by the embedding into the big ring. Its dual is the corresponding big projection followed by an invertible map. The projection of C groups planes four levels apart. On the selected words it is an injective linear transform of the four-vectors
$$
       (V_0+\eta V_4,\ldots,V_3+\eta V_7),\qquad\eta^2=-1.
$$
Indeed the same packing and small multiplication operate on both halves of the slot and commute with this projection. On the single small factor the same side of each logical pair is selected at every digit level. In this case (1) restricts the N projected four-vectors to a subspace of dimension at most N.

## Scalar law and ordinary subspaces

Write $Q=16^8,\ q=Q-99$. By translation use ordinary digits on $[99,Q)$. For one scalar let $v=D(x)-D(x+h)-D(x+k)+D(x+h+k)$ on independent uniform field inputs. Regard each entry as an integer in $[-30,30]$. Let $n(t)$ count quadruples of digits in $[0,15]$ with alternating sum t. Set
$$
                p=n(0)/16^3=171/256,\qquad A=(Q/q)^3p^8.
$$
A specified vector has probability at most $A\prod_l n(v_l)/n(0)$ by counting its four digit words. Every possible v satisfies
$$
                   \sum_l16^l v_l=mq,\qquad m\in\{-1,0,1\}.
$$
For the range of m use the four **actual** representatives in $[99,Q)$, whose alternating sum has absolute value at most $2(q-1)$. On any affine subspace the hit probability is no larger than on its parallel linear space, since the scalar derivative distribution has nonnegative Fourier coefficients, each an ordinary Gowers power. This also holds after any linear projection.

For a linear space of dimension r in the unprojected eight coordinates the scalar hit probability is at most $A(13/5)^r$.

* For r zero use the point bound. On a line the short integer vectors are rationally collinear, since each two-row minor has absolute value at most $2\cdot30^2<q$. If any has nonzero m, its nonzero multiples in the support are only itself and its negative. Its highest digit has absolute value at least 14. Otherwise the first nonzero digit of each vector has absolute value 16 by the zero sum, so again at most a pair of nonzero vectors occurs. The line costs at most $A(1+2\max_{|t|\ge14}n(t)/n(0))$.
* For $r\ge2$ try all three m. On fixing m, reveal three of the four input words digit by digit upwards, padding them to all Q values, and generate the fourth by the ordinary sum using $mq$. At any digit where the subspace requires a particular value given earlier coordinates, at most $n(0)$ triples of current digits can work. In fact the fourth digit is determined modulo 16 by the other three, so every successful triple is included among the $n(t)$ quadruples for the prescribed alternating value t. Exactly $8-r$ coordinates are constrained by the projection ranks. This costs at most $3(Q/q)^3p^{8-r}$, as claimed.

## Projected subspaces

Here the desired scalar bound on a projected space of dimension r is $A(71/25)^r$. Use four complex coordinates for a short vector, writing a formal imaginary unit in place of $\eta$. Reduction to the field sends this unit to $\eta$. If a Gaussian integer reduces to zero, its squared modulus is divisible by q.

For each v introduce integer carries $c_{-1}=0,c_7=m$ and
$$
 v_l=16c_l-c_{l-1}-m(3\,1_{l=0}+6\,1_{l=1}).
$$
They exist uniquely by the weighted sum and $99=3+6\cdot16$. They satisfy $|c_l|\le2$ by induction. Write $u_l=c_l+\eta c_{l+4}$ for $0\le l<4$. For fixed m the projected v is an invertible affine transformation of u. Its linear part is $16I$ minus the shift with wrap $\eta$, and the two additive corrections in its first coordinates are $-4m,-6m$. The determinant $16^4-\eta$ is nonzero since $16^8+1\equiv100\bmod q$.

Here is the carry counting bound. For fixed m suppose the feasible carries $c_0,\ldots,c_6$ lie in a real affine space of dimension at most t. Reveal them in order. There are at most t steps admitting an increase of projection dimension. A determined carry costs at most one in the normalized product $\prod_l n(v_l)/n(0)$. A free one costs at most $1/p$ since $\sum_{a\equiv b\bmod16}n(a)=16^3$ for every residue b. For $m\ne0$ include also a factor
$$
       \rho=\frac{\max_{|a|\ge15}n(a)+n(30)}{n(0)}=\frac{43}{144}
$$
in the total. Indeed $|v_7|=|16m-c_6|$ is at least 15 unless $c_6=2m$. That exceptional branch has $|v_6|=30$ whenever feasible. At a determined sixth carry use its single branch. For a free sixth carry bound ordinary branches by $\max n(a)/(p n(0))$ over $|a|\ge15$ and the exceptional one by $n(30)/n(0)$. Thus at fixed m the normalized cost is at most $p^{-t}$ for m zero and $\rho p^{-t}$ otherwise.

* For projected dimension zero only v zero can occur, by shortness. For dimension one the projected short vectors themselves lie in a complex line. Indeed every two-row Gaussian minor reduces to zero and has squared modulus at most $4\cdot60^4<q$. Thus the possible v lie in real dimension at most two. If m ever varies, fixing m leaves at most one real dimension because it is a nonzero real linear functional of v. Otherwise m is zero on this span. Use the larger of $p^{-2}$ and $(1+2\rho)p^{-1}$ in the normalized bound.
* For dimension two or three fix m and use the affine condition on u. The complex affine dimension of these short Gaussian vectors is at most r. Indeed each $(r+1)$-row minor of differences reduces to zero. With $a=r+1$, each entry of this minor has real and imaginary parts of size at most four. Hadamard's bound on its squared modulus is $(32a)^a<q$ for $a=3,4$. Hence the real affine dimension of the carries is at most $2r$. The normalized bound is $(1+2\rho)p^{-2r}$.
* Dimension four has probability at most one.

All three bounds give the stated $A(71/25)^r$ by `disjoint_lifts.py`.

## Tensoring and cost

For a linear space of dimension at most N in the N blocks, order the words and let $r_i$ be the successive increases of its projection rank. After earlier words are fixed the next block lies in a prescribed affine space of dimension $r_i$, or is impossible. Independence gives a product of the scalar bounds above, with $\sum r_i\le N$. Thus (1) is at most $(13A/5)^N$ for a whole interior and $(71A/25)^N$ for an endpoint. Taking eighth roots gives 104 and 52 bits for the interior, 100 and 50 for the endpoint. The standalone arithmetic replay is `python3 disjoint_lifts.py`. The constant case uses a separate negligible fee. The nonconstant bounds hold at each chosen z and need no extra union over choices of lifts.
