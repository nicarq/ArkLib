# Three weights give 225 further shifts

Consider [one helper](argument.md#address-and-rank-tests) with a uniform big image, and three distinct nonzero weights among its eight bands. The [initial count](argument.md#the-raw-direction-and-the-remaining-polynomial-directions) gives one full raw direction and two polynomial directions, or $511+512=1023$ dimensions. Even if D0 costs zero, the resulting estimate for $m=12$ with eight bands is larger than $2^{-29}$. This section raises 512 to **737**. All calculations use the original 256 coefficients per chunk.

## The projection and its two probability bounds

Let $a=(a_0,a_1,a_2)$ be the selected weights. Project the three coordinates by
$$
      \pi(z)=(a_0z_1-a_1z_0,\ a_0z_2-a_2z_0).
$$
The raw direction vanishes. For each of the eight chunks and each of its eleven digit planes, project its [polynomial column](words.md#one-big-image-supplies-eight-independent-chunks) in this way. We get 88 columns in $P_{255}^2$. The 256 coefficients of each chunk are independent uniform input words. Each word generates all eleven planes together.

Use the [word bound](words.md#a-test-on-one-input-word) with constants
$$
         A=3/40,\qquad B=59/100.
$$
Require the cap for the first two weights to be at most $A$, and for all three to be at most $B$. The [integer counts](triples.py) check all 24 non-opposite pairs and all 56 triples drawn from $\{-4,-3,-2,-1,1,2,3,4\}$. Every such triple contains a non-opposite pair. We place that pair first. Common nonzero rescaling and permutation preserve the conditions.

In one position the chance of prescribing all eleven first components is at most $A$. The chance of prescribing all eleven values of any nonzero linear form on the two components is at most $B$, since $\pi$ is onto. Prescribing both components costs at most $A<B^2$.

Here is a consequence for a single fresh chunk. Take a fixed rank-$r$ linear system on 256 coefficient pairs. Impose the same system with specified right sides on **all eleven planes**. The probability is at most $B^r$. To see this, put the equations in row echelon order, grouping the two coordinates of each position together. Process the positions from last to first, revealing the underlying words. A position with one pivot imposes a nonzero linear form after the later positions are fixed. Two pivots prescribe both components. The costs multiply to at most $B^r$. The one-component version using just the first coordinate costs $A^r$. This argument never splits the planes of one word into independent draws.

## Two columns from four chunks

Expose chunk 0. Except with probability at most $A^{33}$, one of the eleven columns $P=(a,b)$ has a first component of degree at least $256-33=223$. Failure would prescribe zero on every plane in the top 33 positions. Fix such a column by a deterministic rule and put $p=\max(\deg a,\deg b)$.

Expose chunks 1 through 3. We need a constant linear combination $R=(c,d)$ of these 33 columns with
$$
           \deg Q\ge p+204,\qquad
           \deg\gcd(a,c)\le33,\qquad Q=ad-bc .
$$

* If all candidate determinants have degree below $p+204$, their top 52 coefficients starting at $p+255$ vanish. Exposing each chunk from high to low, the coefficient at $p+j$ prescribes a nonzero linear form at position $j$ from positions above $j$. Its coefficients are the leading pair of $P$ with a sign and permutation. All eleven planes have to pass. The cost is at most $B^{3\cdot52}$.
* If the common gcd of $a$ and all candidate first components has degree at least 34, some monic divisor of $a$ of degree at least 34 divides every first component. There are at most $2^{255}$ monic divisors by unique factorization, counting multiplicities. For a fixed divisor of degree $j$, reduction from $P_{255}$ has rank $j$ since $j\le255$. The one-component bound gives at most $2^{255}A^{3\cdot34}$ in total.
* Outside these failures, choose one linear combination satisfying both conditions. The determinant condition excludes one proper linear subspace of the 33 coefficients. For every distinct irreducible factor of $a$ whose common valuation can be improved over that of $a$ alone, exclude combinations making the first component divisible by one power more than the common valuation. This excludes at most 255 further proper subspaces. Each has fraction at most $1/q$. Since $q>256$ a simultaneous choice exists.

## A residue that kills the first two columns

Set $f=\gcd(a,b,c,d)$ monic, $H=Q/f$, and $n=\deg H$. We have
$$
      394=223+204-33\le n\le510 .
$$
Choose $t\in F$ so that $(x,y)=(P+tR)/f$ has $\gcd(x,y,H)=1$. For each irreducible factor of $H$, at least one of the two divided columns is nonzero modulo that factor, so at most one value of $t$ makes both coordinates vanish. There are at most 510 factors. Use the linear map
$$
   \Phi(U)=x U_2-y U_1 \pmod H .
$$
It kills all polynomial multiples of $P$ and $R$, because on $P u+R v$ the determinant before reduction equals $H(v-tu)$. See [reducedDeterminant](QuotientChecks.lean). Their first 256 shifts each are independent over $F$ since $Q\ne0$. The map and these 512 shifts use only the first four chunks.

## Four fresh chunks

Apply $\Phi$ to the columns from chunks 4 through 7. Write $W_j$ for the span in $F[Z]/(H)$ of their shifts by $1,Z,\ldots,Z^{j-1}$ and put $W_0=0$. If $\dim W_{256}<225$, the increasing sequence has stabilized since a strict increase at every step would give dimension at least 256. The recursion $W_{j+1}=W_1+ZW_j$ then preserves equality. See [stationaryShifts](QuotientChecks.lean).

The stable space is an ideal of the polynomial quotient, so it consists of the multiples of a monic divisor $D$ of $H$, with dimension $n-\deg D$. Indeed its preimage is a principal ideal containing $H$. Thus $\deg D\ge n-224$ and **the same divisor** divides the determinants of all 44 fresh columns. This also works for repeated irreducible factors.

Fix such a divisor of degree $j$. The map from $P_{255}^2$ to $F[Z]/(D)$ taking $U$ to $xU_2-yU_1$ has rank at least $\min(256,j)$. Choose a constant vector $(s,1)$ with $x-sy$ a unit modulo $D$ by excluding at most one scalar per irreducible factor, using $\gcd(x,y,D)=1$. Its first $\min(256,j)$ shifts have independent images. The echelon bound on all eleven planes of each of the four fresh chunks and a union over divisors cost at most
$$
            2^n B^{4\min(256,n-224)} .
$$
The divisor count depends on the actual reduced degree $n$. Substituting 510 only in the first factor loses too much.

The [exact rational comparisons](triples.log) give
$$
 A^{33}+ B^{156}+2^{255} A^{102}
       +\max_{394\le n\le510} 2^n B^{4\min(256,n-224)}
       <2^{-118}.
$$
The maximum occurs at 394. Independently of any assumptions about the opening, this proves that except on this event we can choose 225 further shifts with independent images under $\Phi$. Together with the 512 killed shifts these give 737 independent vectors after projection by $\pi$. The four-chunk split is used in the probability proof. The [saved fixture](history.cpp) directly checks a minor by row reduction on 737 shifts from just three digit columns.

## Returning to the opening

Lift the 737 shifts to the actual B0 and D0 changes. In the first 512 shifts lift the constant combinations that gave $P$ and $R$, including their simultaneous D0 components. Keep the entire pure raw direction and any [pure opening shifts](argument.md#the-raw-direction-and-the-remaining-polynomial-directions). These vanish under $\pi$, so the 737 dimensions are additional. For the paired bound keep the 192 short shifts of each of the first two columns and **none** of the extra 225. This retains the inclusion required in the [shift argument](argument.md#why-the-short-space-matters). We obtain
$$
            g=511+737+o_{256},\qquad h=511+384+o_{192}.
$$

| Strip $m$, local bands | Opening condition | Both factors | One factor | Per-row risk below |
|---|---|---:|---:|---:|
| 12, eight | Scalar, one nonzero opening | 15,320 | 7,868 | $2^{-159}$ |
| 12, eight | D0 zero | 15,128 | 7,740 | $2^{-927}$ |
| 12, eight | General, two openings with normalized degree at least 64 | 15,319 | 7,868 | $2^{-163}$ |
| 14, four | Scalar, one nonzero opening | 15,324 | 7,870 | $2^{-143}$ |
| 14, four | D0 zero | 15,132 | 7,742 | $2^{-911}$ |

Use this rank exception **in place of** the initial digit bound. Still charge the anchor and the raw direction. Even ten separate copies of the resulting exception including row risks cost less than $2^{-114}$ before selection. The [same transfer](argument.md#counting-and-transfer) proves both joint tails. The [controls](triples.log) include 16,384 small binary shift spaces checked against the gcd formula. The two-weight case with eight local bands still misses the target by this method, even giving it all 511 shifts in its single projected dimension and zero opening cost.
