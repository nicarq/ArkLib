# Repeated earlier images and arbitrary placement

The goal is to certify the [rank comparisons](README.md#two-ways-to-qualify-without-seeing-the-target) from the fixed input. The main example has $T_0[i]=U_{\pi(i)}$. Every $\pi$ is allowed, including a constant map. The argument extends to the selected images below.

## Choosing only some images

Among $I_b$, choose some nonzero earlier rows. Group identical chosen rows into labels. Require the distinct representatives to be independent over **each** of the two large fields. This makes the chosen label values jointly uniform big entries. Other observations may depend arbitrarily on them. We only use their marginal law and never fix the other observations in the probability estimate. Define
$$
 D=\#\{\text{chosen indices}\}-\#\{\text{distinct chosen labels}\}.
$$

For blocks 24–28 omit structurally zero product rows. If none remain, use the earlier zero case. From the 256 low positions exclude any column touched by the root matrix $M[I_b]$ itself. Also exclude any column where a remaining product row uses an unchosen image, including a zero image. Count the union of the excluded columns as $p$. Each retained column is free to vary while all earlier observations stay fixed. Its entries in the live rows are digit slots of chosen labels. It suffices that
$$
             p\le 211-D+27. \tag{1}
$$
The one-extra-direction test can delete one further column. Its direction is a single coordinate. The proof also works with any smaller set of columns that remains free and passes the actual residue or occurrence test below.

For block 23 use the same exclusions only on the variable part of rows 65–68. The positions below 128 in row 65 and all of rows 60–64 are fixed by the earlier coins and request. The sufficient condition is
$$
             p\le82-D+7. \tag{2}
$$
We will also exclude the target band itself if it is low.

For an arbitrary coordinate assignment with no zeros, take every index. If there are $g$ distinct labels then at most $g$ low positions are touched by $M[I_b]$, and $D=|I_b|-g$. Both conditions hold even if many labels repeat. For inputs with zeros the exclusions in (1) and (2) are essential.

## Why a symbolic rank witness gives a probability

Allow one formal variable over the chosen large field for each of the eleven projected digit slots of each selected label. The actual values of different slots of a label can be highly dependent. Each selected label alone is uniform on $q^{2048}$ values, where $q=2^{32}-99$. A projected variable determines its complete short slot.

Take a minor with nonzero determinant polynomial. Its degree in each variable is at most nine. Choose any evaluation with nonzero determinant over a field extension, then replace the variables in order by their actual values. If the final determinant is zero, some step changes a nonzero value to zero. Fix the other labels and record the other ten slots of the current label. The determinant before that step is fixed and nonzero on this event. As a polynomial of the missing projected slot it has at most nine roots. Thus each transition costs at most
$$
            9\,8^{20480}/q^{2048}<9\cdot 2^{-4095}.
$$
Here we count all possible records of ten slots, without dividing by the probability of any particular record. The rare records where the last slot is almost determined are included. [slotRoots, firstZero and dependentMinor](Completion.lean) give this sum for an injective record and entry. For the common tag type take the other complete label values and ten digit slots, in the order for each step. A determinant uses at most $211\cdot11$ variables.

All rank arguments below take place over the rational function field of these variables. One maximal nonzero minor suffices. If an indicated row is outside the span of the others symbolically, preserving full symbolic rank preserves that fact because the rank with that row deleted cannot increase on evaluation.

## Dense linear combinations outside the chosen images

There is also a test that uses the actual linear constraints on the low positions. It permits the root matrix to touch every column. For windows 24–28 let $C$ be any set of column positions where every structurally live row reads a chosen image. For each sign take the projection of $\ker M[I_b]$ to the first 256 entries and intersect it with the space supported on $C$. Call this space $V_C$. The projection comes before the support restriction. A variation of the low entries can use the tail of the tape to keep $z$ fixed.

* If every chosen image occurs once, it suffices that $\dim V_C\ge n+1$ on each sign for $n$ live rows. After one extra observation the available low space loses at most one dimension. Choose $n$ surviving independent directions in $V_C$. In the symbolic matrix the entries on the live rows and $C$ are all distinct variables. They admit an assignment on which these directions pair with the live rows as the identity matrix, by extending the directions to a basis. This gives the required nonzero minor. In particular, if the total observation deficit is $\delta$, one can discard at most $\delta$ indices to get a common independent set by intersecting two row bases. Removing their affected columns loses at most $11\delta$ positions. Thus $256-11\delta-\dim(L\cap X^*)\ge10$ on each sign suffices, where $X^*$ is the low-supported dual. The dimension here is for one sign.
* With repeated labels and all nine rows live, map each vector in $V_C$ to its eleven sums over column residues modulo eleven. Rank at least ten of this map on each sign suffices. After the extra observation at least nine dimensions remain. Assign a common slot vector to all labels. The nine consecutive rows act by successive cyclic shifts on the residue sums. The character and Vandermonde argument for window 23 below gives a nonzero minor of size nine. In both tests the directions are computed from fixed input maps, independent of the actual label values.

For window 23 use the kernel of $(M[I_b],U_a)$ with the entire target fixed. Take $C$ in just one half with all its variable entries from chosen images. With distinct labels, dimension at least nine of the low directions supported there suffices on one sign. With repeated labels, rank at least nine of their residue sums suffices. In both cases quotient by the fixed rows as in the last section below.

## Two facts about the digit order

By the [slot layout](../retained/argument.md#one-block-at-a-time), at product row $j$ and column $k$ the digit-slot number is
$$
           (256j+k-16768)\bmod11.
$$
The step between rows is three modulo eleven. The nine rows therefore use distinct slots within each column. Repetition of an earlier label cannot put the same formal variable into two rows of a single column.

**A cyclic minor.** Take $h$ distinct rows and $h$ columns of distinct residues modulo eleven in the variable region. Assign the same eleven indeterminates to every chosen label, one per slot. Each indeterminate occurs at most once in any row or column. The determinant has a unique term with lexicographically largest vector of exponents. In order of indeterminates, take every occurrence in still-unused rows and columns. The occurrences are disjoint and the remaining bipartite graph is complete, so this choice extends to a permutation. Any maximum must take all of them at each step. The coefficient is $1$ or $-1$, so the original minor was nonzero. [controls.py](controls.py) checks every row and residue subset of matching size.

**A variable absent from pivot columns.** Suppose a row is redundant in the symbolic matrix. Its coordinate unit vector cannot belong to the column span, by applying a row relation with nonzero coefficient there. Choose column pivots. A variable occurring in this row must appear in the pivots somewhere. Otherwise translate that variable by one in the rational function field. The pivots are unchanged and rank is preserved by this automorphism. In the column under consideration the change equals the forbidden unit vector. [pivotForces and noUnit](Middle.lean) verify the subspace implication.

## Windows 24–28

Let $s$ count retained columns after any extra deletion and $u$ count their residues. Suppose there is a minimally dependent set of $h$ live rows. Every row in this set is redundant within it. If $u\ge h$ the cyclic minor already contradicts dependence. Otherwise, in the restricted matrix the pivots contain at most $h(h-1)$ distinct variables, which must cover **all** the variables there.

The matrix has $hs$ variable entries. To bound repetitions keep one occurrence of each chosen earlier label's eleven-slot group. All remaining groups together supply at most $u(D+8)$ additional entries. Indeed a group lying in one row occupies eleven consecutive columns and contributes at most $u$ positions. A split group can contribute at most $u$ on each side. At most eight internal boundaries can split groups. The first occurrence of a group never repeats a slot variable within itself, even across a split. Thus
$$
 hs\le h(h-1)+u(D+8). \tag{3}
$$
By (1), $s\ge255-p\ge17+D$. Since $h\le9$ and $u<h$, (3) is impossible. See [repeatedWindow](Middle.lean) with $g=211-D$. The same proof applies whenever the exact residue count rules out (3) for all $u<h\le n$, with $n$ the number of live rows.

This proves full row rank on both signs before the extra direction and on the required sign afterwards. The [forward or free-component test](README.md#two-ways-to-qualify-without-seeing-the-target) now applies.

## Window 23

Remove the low target band of 64 consecutive positions. For a high target discard a low band for this calculation only. Let $s$ be the remaining allowed column count and $b$ the count in the right half, positions 128–255.

If a half has at least nine available residues, restrict to it. The left half has six fixed rows and three variable rows. The right has five fixed rows and four variable rows. Assign a common eleven-slot vector to every label. The subspace of vectors constant on residue classes has dimension at least nine on these columns. Modulo the fixed rows its image has dimension at least the number $m$ of variable rows.

Over a splitting field take the eleven characters of the cyclic residue group. They are a basis since the field characteristic differs from eleven. Select $m$ whose restrictions are independent modulo the fixed rows. Assign their sum as the common vector, shifting the starting residue to match the first variable row. The next $m-1$ rows are successive shifts by three positions. Their coefficients on the selected characters form a Vandermonde matrix at distinct nodes, since three is coprime to eleven. Thus all $m$ rows are independent modulo the fixed rows. [cyclicWitness](Completion.lean) proves the linear independence from the chosen directions and nodes. One free component follows, even after extending the row vectors to all columns.

Otherwise both halves miss at least three residues. In the untouched 128 positions that excludes at least 33 coordinates. In the remaining interval of 64 positions it excludes at least 16 more. It follows that $p\ge49$, $s\ge192-p$ and $b\ge97-p$ by [halfCounts](Middle.lean).

If none of rows 65–68 is free, the entire nine-row matrix has rank at most eight. At most $4\cdot8=32$ variables occur in its pivot columns. All variables occur somewhere in these four rows. Their $3s+b$ entries include at most $11D$ repetitions. Thus $3s+b\le32+11D$, contradicting (2) and the preceding bounds by [mixedWindow](Middle.lean) with $g=82-D$. This proves the remaining case.
