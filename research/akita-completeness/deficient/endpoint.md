# Expose only the endpoint multipliers

Fix the request, setup-independent early coins and one target in the six windows. Work on the raw, shared uniform tape before first-success selection, as in `reverse/README.md`. First fix the local T0 values z. Fix the seven whole interior T1 products next. On this fiber the remaining tape is uniform affine. Reveal only the target multipliers belonging to the live retained endpoints, at most eight big entries. The interiors have known digits and their contribution to each character is an additive linear phase in the remaining tape, up to a constant.

If either component still has a varying endpoint, there is a comparison for the target. Choose one varying line over the component field. Integrate separately over its affine cosets. A direction in the tape lifting this line exists by linear algebra. Any extra kernel directions can be fixed as part of taking cosets. The additional phase on each coset is affine linear over the scalar field. All choices of directions and of comparison are made from z and the fixed request before seeing the output. No new randomness is required.

* A line moving only one retained half makes its 1,024 words independent uniform. Apply the scalar pivot bound of `affine/argument.md`. Any added linear phase just changes the per-word frequencies in the maximum defining that bound. Alternatively the three-group argument below can use the whole half as target with three empty groups.
* A line moving both retained halves gives the pair $(x,\lambda x+b)$ of `residualrank/split.md`. For a nonmonomial multiplier, keep exactly its three groups and its 512-word target. The additional affine phase disappears from the absolute value after the first differencing, since its derivative is constant in x. The original bound below $2^{-194}$ per target choice applies.
* For a monomial multiplier, the mean absolute bias per nonconstant output character is below $2^{-128}$, allowing all offsets, slopes, shifts and added linear phases. The proof follows. A whole interior with only one sign varying is another instance, since the two halves are then related by a nonzero scalar and a translation.

The two halves in the last statement must occupy distinct blocks of target multipliers, as in the physical layout. This is a bound on average over the original setup, with the indicator for choosing this test. The pointwise bound only reads the revealed multipliers. Dropping the indicator after applying the bound is valid. This comparison does not assume that those multipliers are independent after any earlier observation.

## A single pair of field words

Let $Q=2^{32}$ and $q=Q-99$. Let $h_a(x)=\psi(a\cdot D(x))$ for a fixed nontrivial additive character of $\mathbb F_q$ and the eight logical hexadecimal digits. Up to a fixed input translation and constant output shifts in each digit, $D$ is the ordinary digit expansion of the unique representative in $[99,Q)$ by `excess/argument.md`. Translations and constant phases have no effect below. Define
$$
 A_c(a,b)=\max_{r,t\in\mathbb F_q}
 \left|\mathbb E_x h_a(x) h_b(cx+r)\psi(tx)\right|,\qquad c\ne0.
$$
For a uniform independent octet a and fixed b,
$$
 (\mathbb E_a A_c(a,b)^{20})^2
 \le \mathbb E_{a,a'} A_1(a,-a')^{20}.                                      \tag{1}
$$
Indeed choose maximizing $r,t$ for each a. Substitute $y=cx+r$ and write $f_a(y)=h_a((y-r)/c)\psi(t(y-r)/c)$. With normalized inner product, $A_c=|\langle f_a,\overline{h_b}\rangle|$. Replace every unit vector $f$ by $(f\otimes\overline f)^{\otimes 10}$, so the inner product becomes its absolute twentieth power. Apply Cauchy–Schwarz to the average of the first vectors against the fixed second vector. The squared norm of that average is $\mathbb E_{a,a'} |\langle f_a,f_{a'}\rangle|^{20}$. The two arguments differ by a translation in x and the modulations differ by a linear phase. This proves (1).

## A uniform bound on shifts of slope one

For $\theta\in\mathbb F_q$ put
$$
 d_m(\theta)=\frac1{16}\left|\sum_{j=0}^{m-1}\psi(j\theta)\right|,
 \qquad \rho(\theta)=\max_{0\le m\le16}\bigl(d_m(\theta)+d_{16-m}(\theta)\bigr).
$$
Fix a shift $r\in[0,q)$ and frequency t. Let $\theta_j=a_j+b_j+16^jt$ for $0\le j\le7$. Write $\rho_j=\rho(\theta_j)$. The normalized absolute sum at $c=1$ is at most
$$
 \frac{Q}{q}\left(\prod_{j=0}^5\rho_j\right)
       (\rho_6\rho_7+2/256)+198/q.                                          \tag{2}
$$

To see this, extend the input representatives to $[0,Q)$. Sum the nonwrapping addition by r with outgoing carry zero and the addition by $r+99$ with outgoing carry one. The second branch gives $x+r+99-Q=x+r-q$ on its valid range. Padding the input introduces 99 terms and the two ranges overlap in 99 places, explaining the error. Both addends are less than Q.

In either branch, fix all the carries. For each digit j the input ranges over an interval, and the output digit differs from that input by a fixed amount. Its contribution in absolute value, normalized by 16, is $d_m(\theta_j)$ for the interval length m. For each incoming carry the two outgoing lengths sum to 16. Thus summing carry paths through the six low digits costs at most $\prod_{j=0}^5\rho_j$. For each branch independently take the worst incoming carry to digit 6 for the two digits left.

Write $r=16^7R+16^6d+r_0$ with $0\le d<16$ and $0\le r_0<16^6$. At digit 6 the two effective addends are $s=d+e$ and $s'=d+\epsilon+e'$, where $e,e'\in\{0,1\}$ and $\epsilon=\lfloor(r_0+99)/16^6\rfloor$. Allow the carry 2 to digit 7 to absorb any increase of R in the second branch. For $c=0,1,2$ define
$$
 m_c(s)=\#\{0\le x<16:\lfloor(x+s)/16\rfloor=c\},
 \quad u_c=d_{m_c(s)}(\theta_6),\quad v_c=d_{m_c(s')}(\theta_6).
$$
Then $U=\sum u_c,V=\sum v_c\le\rho_6$. For effective addition $R+c$ at digit 7 let $B_c=d_{\min(16,R+c)}(\theta_7)$ be the wrapping contribution, and let $A_c=d_{16-\min(16,R+c)}(\theta_7)$ be the other contribution. Hence $A_c+B_c\le\rho_7$, $|B_c-B_1|\le |c-1|/16$. The triangle inequality for sums on nested intervals gives
$$
 \sum_c |v_c-u_c|\,|c-1|\le
 (|m_0(s')-m_0(s)|+|m_2(s')-m_2(s)|)/16\le2/16.
$$
Here $m_0(s)=(16-s)_+$ and $m_2(s)=(s-16)_+$, and $|s-s'|\le2$. Consequently
$$
 \sum_c(u_c A_c+v_cB_c)
 \le U\rho_7+(V-U)B_1+2/256
 \le \rho_6\rho_7+2/256.
$$
This yields (2) without a factor two for the two branches.

For $\theta$ uniform let $z\in[0,\pi/2]$ be the absolute principal phase angle of $\psi(\theta)$ divided by two. For $z\le\pi/16$, concavity of sine on $[0,\pi]$ gives $\rho=2d_8$. For larger z the geometric sum gives $\rho\le1/(8\sin(\pi/16))<13/20$. Orthogonality therefore yields
$$
 \mathbb E\rho^{20}\le [x^{70}]\,(1+\cdots+x^7)^{20}/8^{20}+(13/20)^{20}
 < (0.85006)^{20}.
$$
At fixed t the eight frequencies are independent uniform when a is uniform independent of b. Apply the triangle inequality in the twentieth norm, with $\beta=0.85006$. The product term in (2) has norm at most $\beta^6(\beta^2+2/256)$. The bound is uniform over r. The maximum over t costs at most $q^{1/20}<3.0315$ on the product term only. Thus
$$
 (\mathbb E A_1(a,-a')^{20})^{1/20}
 \le \eta=(Q/q)3.0315\,\beta^6(\beta^2+2/256)+198/q .
$$

## A full monomial pair

Within each of the two retained halves the pullback coefficients form 1,024 octets. The physical packing in `affine/argument.md` gives independent uniform octets on each side. For one active small component, on the **raw inputs** to `law/prefix.hpp` the mate of j is $j\mathbin{\mathrm{xor}}64$. For $0\le j<64$ the coefficient on $j+64$ is $\sigma$ times that on j, where $\sigma^2=-1$. Indeed the three nonsingleton coordinates use $(I-\sigma J)a+(I+\sigma J)b$ with J the reversal. Taking duals gives $\sigma J$ since $\sigma J(I-\sigma J)=I+\sigma J$. The triple b already reverses the raw second triple, so the two reversals cancel. The singleton has the same scalar relation. `raw_mates.py` checks this against every column of `pack` on both signs. Stride 256 keeps every digit of a word in the same matched pair. Thus any choice of one octet in each matched pair is independent uniform. With both components active the full pullback is uniform. The two distinct halves use disjoint setup entries on the unconditioned tape.

For each monomial choice the 1,024 scalar pairings have a cyclic shift and nonzero scalar slopes, with wrapping factors prescribed by the sign. Split the pairings into two classes, each using at most one octet per matched pair on each half. The choices are edges between matched pairs of the first and second halves. Every vertex has degree two, so every component is an even cycle, allowing double edges. Alternate the two colors.

For fixed monomial, write $W=\prod_i A_{c_i}(a_i,b_i)$, which bounds the absolute bias pointwise for every offset and added affine phase. The uniform scalar coordinates of x are independent along the line. By Cauchy–Schwarz across the two classes of pairings and independence within each class on the original tape, (1) gives
$$
 \mathbb E W^{10}\le \prod_{i=1}^{1024}(\mathbb E A_{c_i}^{20})^{1/2}
 \le \eta^{5120}.
$$
There are at most $2\cdot1024(q-1)<2^{43}$ monomial choices, including both signs. Taking a tenth root after summing gives
$$
 \mathbb E\max W\le 2^{43/10}\eta^{512}<2^{-128}.
$$
The exact integer and fractional checks are in `endpoint.py`. This is a mean bound per fixed output character. It does not require simultaneous control of all characters on one tape.

Run `bash check.sh` from this directory. It compares both signs against `monomial/packing.cpp`, reads every projected column of the actual `law/prefix.hpp` packing, checks the mate and the inverse three-coordinate formula, and reruns `endpoint.py` and `halves.py`.
