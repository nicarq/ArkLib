# Counting inputs without fixing the columns

## Statement

This count addresses the [first quotient condition](products.md#which-rank-statements-suffice). It does not assume a two-symbol pattern. Choose $p\in\{1,2,4,8,16\}$ and template index $t\in[0,p)$. The 1,024 raw rows are copies of their $p$ templates in order. Fix all other templates arbitrarily, subject to two conditions. They are active, and after deleting template $t$ the tail columns span the column image of the others in both big fields. The other templates may have any linear dependencies. These conditions are empty for $p=1$.

In each of the 512 polynomials of template $t$, choose $n$ residue classes modulo 32 and allow the $w=64n$ coefficients there to range over $F$. The chosen residues may vary with the polynomial. Fix every other coefficient arbitrarily. Count the $q^{512w}$ assignments equally. Copies always use the same assignment.

For each admitted input outside the exception, the [joint L3 upper bound](products.md#from-the-comparisons-to-exhaustion) is **0.6058%** in the ideal experiment. Each line has its own exceptional set.

| $p$ | $n$ | Query scope | Exceptional fraction at most |
|---|---:|---|---:|
| 1 | 1 | All queries simultaneously | $2^{-3593}$ |
| 2, 4 or 8 | 1 | All queries simultaneously | $2^{-1481}$ |
| 16 | 1 | One fixed query, any $t$ | $2^{-137}$ |
| 16 | 1 | One fixed query, $t\notin\{2,5,10,13\}$ | $2^{-713}$ |
| 16 | 3 | All queries simultaneously, $t\notin\{2,5,10,13\}$ | $2^{-457}$ |
| 16 | 4 | All queries simultaneously, any $t$ | $2^{-713}$ |
| 16 | 32 | All queries simultaneously, any $t$ | $2^{-75977}$ |

For one fixed query, choose it before counting. The exceptional set may depend on it. The simultaneous lines allow choosing a query after seeing the table, before the coins and setup. A fraction of all assignments is a statement about a finite set. An application can put its entire mass on an exceptional set. There is no assumption of randomly sampled witness coefficients in the protocol.

## Couple the setup images before counting

Use the [column order and short-pair argument](../maskrank/counting.md#the-static-hypotheses). For the static estimate use only the 230 full polynomials at positions 282–511, with all five columns in the tail. If the varying row is in the span of the others on the tail, its restriction to these positions is in their restricted span. In either sign that restriction is determined by at most 15 pivot columns. A pivot has at most $128^w$ possibilities. Each complete tuple identifies all $230w$ words since projection identifies the short pairs and the digits recompose. The cost across the two fields is at most
$$
 2(128^{15}/q^{230})^w.
$$
Lack of an active column in $[43,170)$ forces all words of the varying template in 25 complete polynomials to vanish, costing at most $q^{-25w}$.

Away from those events the new row adds exactly one dimension on the tail and on the whole matrix in each sign. The tail therefore spans and the new row is active. More importantly **the law of $T_0$ is common to all these assignments**. For each sign the full image projects onto the old image. Its kernel is one-dimensional on the new template, hence it is the product of the old image and a free new coordinate. A uniform tape induces the uniform law there. Combine the two signs by CRT and duplicate the template coordinates. Sample that product law once for the counting argument, independently of the assignment. On the static exceptions one can still use these formal values in an upper count and add the exceptions separately.

Consequently, for fixed sampled image values the eleven possible pure rows are fixed. [fullImage](SideLaw.lean) proves the product image identity given a kernel direction on which the new row is nonzero. Here that direction exists by the tail rank gain. We use the marginal law of $T_0$ at the moment the test is made.

## The opening rows

Let $b$ bound the dimension of a space containing $O,L$ in one sign, fixed independently of the coefficients now being counted. A list of candidate spaces is also sufficient. Write $B$ for the base-two logarithmic upper bound on its length.

* For $p\le2$ use the full space of sequences of period $11p$. Then $b=11p$, $B=0$.
* For $p=4,8$ use the actual eleven pure rows with the space of period eleven for the openings. Then $b=22$, $B=0$.
* For $p=16$ one can enumerate the five opening rows using the [five packing variables and nine position variables](../selectors/openings.md#constructing-e0-e1-and-e2) over the degree-four field. They determine the other templates' partials. Enumerate also the one varied template's 256 base-field words of partial opening. This gives $b=11+5=16$ and $B=32(4(5+9)+256)=9984$. This union counts possible opening data without conditioning the free words on their value.

There is a second option at $p=16$. Each template supplies eleven layers of 256 words per period. A big slot holds eight layers. Set the partial for template $t$ to zero in the five rows of $O$ to get five fixed rows at a fixed query. The possible change is supported on the residue set
$$
 H_t=\left\{\left(\left\lfloor\frac{11t+u}8\right\rfloor-256i\right)\bmod22
       :0\le u<11,\ 0\le i<5\right\}.
$$
Each difference is 22-periodic and vanishes off that set. Include the coordinate indicators of these residues once for **all five** rows. This gives $b=16+|H_t|$, $B=0$ for a fixed query or $B=1792$ after the union over 14 query elements. The [layer enumeration](counts.py) also computes the support directly from all 1,280 physical slots of the five rows. It finds 13 residues for $t=2,5,10,13$ and ten in every other case. No independence of opening coefficients is assumed.

## Keep the first complete packet

For a prospective tuple of L0 masks, put $C_t^*=\sum_{i\bmod p=t}C_i$. It vanishes with probability at most $2^{-128}$ since fixing all but one mask specifies the last. Otherwise it is a unit in the big ring. Its coefficients have magnitude at most 2,048, so zero in either projection would imply zero as an integer polynomial by $2\cdot2048^2<q$. All exponents are multiples of 32. Fix such a nonzero aggregate and all other masks. The varying contribution at column $c$ is exactly $C_t^* M[t,c]$. Multiplication preserves the chosen lanes of the polynomial at position $\lfloor c/5\rfloor$. The true integer response has magnitude at most $51\cdot1024\cdot64<q/2$ per coefficient.

For each potential first failure $r$ of independence modulo the chosen space, use **all** $c$ satisfying
$$
 256r\le6c,\qquad 6c+5<256(r+1).
$$
There are always 42 such columns from at most ten raw polynomials. Freeze the other polynomials. On the touched ones first enlarge the varied words to the centered interval of length $2^{32}$ at density cost $(2^{32}/q)^{10w}<2$. The four low radix-128 digits are jointly independent uniform. Given all four, the top digit is uniform on 16 consecutive values, with the starting point determined by the lower digits.

If the first complete packet belongs to a polynomial that began before this row, freeze just the digits of that polynomial **before** the first retained column. This includes any column whose six response slots straddle the left boundary. Those frozen digits are all lower digits since the polynomial still has at least one later column. See [freezeLowerPrefix](SideLaw.lean). Previous $E$ rows are fixed on passing completions. The remaining lower digits are still independent uniform, and the conditional top-digit count still holds. Dropping the whole crossing polynomial would discard up to four complete packets. The earlier method of waiting for a new polynomial at period sixteen gave a minimum margin of 31 and required six lanes with the 9,984-bit charge.

Suppose $\ell$ of the retained columns are lower and $u$ are top. A prescribed response on them determines the varied input digits there by invertibility of $C_t^*$. Price the lower targets first. Then condition on all lower digits and price the top targets uniformly over their possible translations. The joint target mass on the grid is at most $2^{-w(7\ell+4u)}$. This use of the enlarged grid only counts input digits. The implication from response slots to exact raw values is required on actual passing assignments alone.

A dependent projected row is determined by at most $r+b$ pivot slots. Each such slot has at most $8^w$ possibilities since only its polynomial's selected lanes vary. This holds also for a partial packet at the right boundary. Each projected slot determines the full short slot, and all six retained slots determine the response on a pass. Thus the rank failure event and pass have fraction at most
$$
 2\cdot 2^{-w(7\ell+4u-3(r+b))}
$$
for that row, sign, mask tuple, sampled image and candidate space. The factor two pays the grid enlargement. No step conditions the unfrozen digits on passage.

## Combine the counts

The [two enumerations of the retained packets](counts.py) give the following minima over the sixty row indices.

| $b$ | 11 | 22 | 16 | 26 | 29 |
|---|---:|---:|---:|---:|---:|
| $m=\min_r(7\ell+4u-3(r+b))$ | 57 | 24 | 42 | 12 | 3 |

For both signs, all sixty rows and the candidate spaces, the bound is $2^{8+B-wm}$, since $2\cdot60\cdot2<256$. Average over the common image law and the masks with a nonzero chosen aggregate, with their original masses. For simultaneous queries the counted event can be a union over the queries **inside** this average.

Apply [finiteSlice](SideLaw.lean) at threshold $2^{-46}$ to the mass of this union on passing draws with nonzero aggregate. To include the zero aggregate in $\delta$ one can use threshold $2^{-46}-2^{-128}$ instead. The multiplier over $2^{46}$ is then $1/(1-2^{-82})$. Thus after adding the two static costs, the exceptional fraction is at most
$$
 2(128^{15}/q^{230})^w+q^{-25w}
 +\frac{2^{46+8+B-wm}}{1-2^{-82}}
 \ \le\ 2^{-(wm-B-8-46-1)}
$$
for the listed positive exponents. The last bit covers both the threshold adjustment and the static costs, since $q^{230}>128^{15}2^{7000}$ and $q^{25}>2^{790}$. For example the four-lane count gives $42\cdot256-9984-8-46-1=713$. For a single lane in the worst fixed-query position the number is $3\cdot64-8-46-1=137$.

Alternatively demand simultaneous coverage of every possible nonzero chosen aggregate and all other aggregate masks, still testing responses only on a pass. There are at most $(1+4\cdot1024/p)^{64p}$ tuples of aggregates. Sum over those possibilities before averaging over the sampled images. At period sixteen seven lanes then give exponent $42\cdot448-9984-8198-8-46-1=579$. At periods one and two the enlarged space is fixed without images, so the simultaneous test is deterministic and needs no threshold loss. [The recorded counts](counts.log) give the other cases. A zero chosen aggregate still uses its own mask probability. These stronger counts concern the early test only.

## Removing the tests on the fixed exterior

For $p=16$ there is a count requiring **no assumption on the fixed coefficients**. In the other fifteen templates also vary $u$ coefficients of each of the 230 complete tail polynomials, at any predetermined indices. Expose those fifteen templates one at a time. If a template fails to add a direction on the tail in either sign, the same pivot count as above costs at most $2(128^{15}/q^{230})^u$ even with the other coefficients fixed. Otherwise these templates are active and their tail spans the entire coordinate space in each sign.

Now freeze those templates and apply the preceding argument to the distinguished template. Add $30\cdot2^{-7000u}$ to the bound **before rounding**. In the two cases below, if $e$ is the claimed exponent, $7000u$ and $790w$ both exceed $e+8$. The threshold adjustment factor is below $5/4$. Thus the total divided by $2^{-e}$ is below $5/8+33/256<1$.

| Varied lanes on the distinguished template | $u$ | Total free words | Exceptional fraction, all queries |
|---:|---:|---:|---:|
| 4 | 1 | 134,522 | $2^{-713}$ |
| 32 | 2,048 | 8,114,176 | $2^{-75977}$ |

Averaging the second line over the remaining coefficients gives the same bound for all $16\cdot512\cdot2048=16{,}777{,}216$ free words of a period-sixteen table. This last count gives each distinct assignment equal weight, including those of smaller period. Extremely structured inputs can still lie in the exceptional set. The [fixed placement argument](placement.md) gives separate examples with only one independent setup image.
