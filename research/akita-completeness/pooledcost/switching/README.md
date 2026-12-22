# Charging the high pair by interval

Use [the ideal shared setup](../../historymass/README.md#experiment), a fixed admitted request and ordinary query, and the original [73,231-byte plan](../../refs/schedule-catalog.tsv#L94). All caps, addresses, fresh draws and stops stay fixed. Let $H_3$ denote reaching L3 and exhausting all 4,096 attempts. For the revised score below,
$$
       \Pr[H_3,\ X^\dagger\le4800]\le .003973826553.
$$
This intersection allows arbitrary ranks, supports and dependencies. We also give two estimates on the **unrestricted probability**, conditional only on bounds for raw expectations. Both expectation bounds remain open.

## What to measure

Use the [physical columns](../balanced/opening.md#physical-columns) and the [response and image polynomials](../directscore/README.md#the-score). The pair sums $L_j,M_j,H_j$ are respectively the low, carried middle and high energies. Use the same low and middle residues and a zero high pair on an invalid decomposition. Write $S_j$ for the actual total image energy of column j, and $m_i$ for its number of images. For each j determine the source of its image in [physical row 9](../rotations/grid.md). If that source is structurally zero, put $z_j$ equal to the surcharge in the following table. Otherwise put $z_j=0$, including when a live image happens to be zero.

| Band i | Columns | $m_i$ | Surcharge |
|---:|---|---:|---:|
| 0 | 0–79 | 5 | 2,400 |
| 1 | 80–239 | 4 | 2,050 |
| 2 | 240–271 | 5 | 2,000 |
| 3 | 272–511 | 5 | 2,000 |

With brackets for the average over the 512 columns, put
$$
 \begin{aligned}
 x_j&=(L_j+M_j-19264)/800,\\
 r_j&=\max\left(-5/2,\ (S_j+z_j-4816m_i-194)/(400m_i)\right),\\
 U&=\langle R(x_j)\rangle,\qquad V=\langle P_i(r_j)\rangle,\qquad X^\dagger=U+V,\\
 G_c&=\langle((H_j-c)_+/10000)^4\rangle .
 \end{aligned}
$$
Here $R(x)=((x_+)^2+.32849x_+-.89736)_+^2$. The lower clamp keeps each quartic $P_i$ increasing on the evaluated range. In particular the [earlier score](../directscore/README.md) has a different image term.

The raw measure uses one prospective proposal at L0 and L1 with earlier stops retained, the entire setup and the thirty fresh L2 masks before the opening point. Costs vanish at an earlier stop. The [high-pair estimate](../highpair/proof.md) and [its table](../highpair/curve.csv) give
$$
 \mathbb E_{\rm raw}G_{750}\le\mu_{750}=(377591/10^7)^4,\qquad
 \mathbb E_{\rm raw}G_{950}\le\mu_{950}=(319372/10^7)^4 .
$$

## Conditioning on the shared point

Fix the earlier history, setup, L2 candidate index and masks. On a passing proposal let q be the rejection probability of a single L3 attempt after the point. Put $W=q^{4096}$ there and zero at a stop. We may include in W an indicator of an event A on common earlier values and masks. In particular A can be the score test above. The test must depend only on those common values, without inspecting the candidate index or rejected tapes. Let $p=\mathbb E_{\rm point}W$.

The [column calculation](prices.md) gives eight simultaneous bounds, one for each row of the table there. On good prefixes, for $p\ge2^{-39}$,
$$
            v_i+k_i\log p\le X^\dagger+f_iG_{c_i}.             \tag{1}
$$
The first six rows use $c_i=750$ and the last two use $c_i=950$. An affine lower bound on the left hand side at both endpoints of a positive interval holds throughout by concavity. For $p>0$ the [exact check](mass_limits.py) certifies $\log p\ge -t$ by $p\sum_{j=0}^{64}t^j/j!\ge1$ with $t\ge0$. All checks use the rounded levels and slopes.

Given a common nonnegative upper bound B for p on good prefixes, uniform in the index, use
$$
        \Pr[H_3,A]\le e+F\mathbb E_{\rm raw} B,\qquad
        e=2306/10^9,\quad F=1000421/995000.                  \tag{2}
$$
Indeed sum the [first-passing weights](../../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) only after bounding each point mean, at cost at most $200/199$. Apply the [earlier density](../guards.md) at cost at most $1.000421$. Pay once for the [fixed words and T1 halves](../balanced/opening.md#the-measure-before-the-point) at $205/10^{12}$ and [all designated modes](../rotations/grid.md) at $2305/10^9$ on the selected prefixes. Each B below already covers $p<2^{-39}$.


## The score test

Take $A=\{X^\dagger\le4800\}$, $a=.000360$ and $\lambda=.003590$. Use rows 0 through 5 of (1) on consecutive intervals with breakpoints
$$
        a,\ .001950,\ .033500,\ .300000,\ .640000,\ .965000,\ 1 .
$$
At both ends of the interval for row i, [the margins](mass_limits.log) give
$$
     v_i+k_i\log p\ \ge\ 4800+ f_i\mu_{750}(p-a)/\lambda .
$$
The smallest certified margin is .890839. For $p>a$ the event holds, so (1) implies $p\le a+\lambda G_{750}/\mu_{750}$. This also covers smaller p. Equation (2) gives the claimed $e+F(a+\lambda)\le.003973826553$.

## Two bounds without a score test

Use the full event, $a=10^{-7}$ and $h=1200000G_{950}$. For each center b below set $d=5230-b$. Rows 6 and 7 respectively on $[a,.8]$ and $[.8,1]$ give
$$
  b+d(p-a)\le v_i+k_i\log p\le X^\dagger+h .
$$
Thus we may use $B=a+(\min(d,(X^\dagger-b)_+)+h)/d$ by $p\le1$. The following separate conditions each suffice for $\Pr[H_3]\le.004$ by (2).

| b | d | Sufficient upper bound on $\mathbb E_{\rm raw}\min(d,(X^\dagger-b)_+)$ |
|---:|---:|---:|
| 1,850 | 3,380 | 12.190206224 |
| 1,920 | 3,310 | 11.911891011 |
| 2,050 | 3,180 | 11.395019900 |
| 2,250 | 2,980 | 10.599833576 |
| 2,500 | 2,730 | 9.605850671 |

The integrand is at most $\min(d,(U-t)_+)+\min(d,(V-b+t)_+)$ for any split t.

For a square put $b=1850$ and $D=11310000$. Use rows 6, 6 and 7 on $[a,.1],[.1,.8],[.8,1]$ with $r=5500,1850,1850$ respectively. The endpoint checks now give
$$
      b+D/(4r)+r(p-a)\le v_i+k_i\log p\le X^\dagger+h .
$$
Apply $u\le D/(4r)+ru^2/D$ to $u=(X^\dagger-b)_+$ and use $r\ge1850$. Since $p\le1$,
$$
     B=a+h/1850+\min(D,(X^\dagger-1850)_+^2)/D
$$
suffices. Equation (2) yields the target if
$$
        \mathbb E_{\rm raw}\min(11310000,(X^\dagger-1850)_+^2)
                    \le \mathbf{37335.415598}.
$$

## Verification

[LogSegments](../pool/modules/LogSegments.lean) proves the passage to logarithms, interpolation by concavity and the pointwise score and square implications. [SwitchFees](../pool/modules/SwitchFees.lean) proves the linear implication, the split and the numerical budgets for the score test, the linear test at 1,920 and the square test, given their mean and comparison hypotheses. The physical laws, column comparisons and event transfers use the written proofs and rational checks. Run `bash pooledcost/check.sh --kernel` from the research directory to replay the scripts and Lean modules.
