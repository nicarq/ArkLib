# Which early rows survive moving the root?

[Overview](argument.md) · [Counting program](activation.py) · [Intersections](windows.cpp) · [Exact output](activation.json) · [Index checks](Placement.lean)

## Scope

Use the direct, single-claim, 30-variable fp32 layout with the [early opening equations](../selectors/openings.md). Let $q=2^{32}-99$, $Q=q^4$ and $R_d=\mathbb F_q[X]/(X^d+1)$. A big slot contains 2,048 base-field words, a small slot 128. The common setup has independent uniform words at distinct addresses. This is the shared prefix in [Akita, page 32](../refs/akita.pdf#page=32). The ordinary points at the root and next opening are independently uniform in the quartic extension at their respective steps. Count events in the original probability space, before conditioning on success.

Take six distinct labels uniformly without replacement from 0 through 1,023. In those blocks draw respectively 10, 10, 9, 9, 9 and 9 distinct positions $k$ uniformly from 0 through 2,559. These six draws are independent given the labels. Each entry adds $\pm128^{k\bmod 5}$ to coefficient zero at position $\lfloor k/5\rfloor$ of its block. Signs can be fixed in advance. Positions in different blocks may coincide. Multiple digits can contribute to a single coefficient. Their total absolute value is bounded by $\sum_{i=0}^4 128^i<q/2$, and the signed digits are already balanced. The placement and signs are independent of the setup and ordinary points. The SHAKE experiments implement a reproducible approximation to these ideal random draws.

**Claim.** The joint mass of reaching $S_2$ and having any of its rows 12, 13, 14 or 23 zero is less than $1118/10^6$. No assertion about the probability of reaching $S_2$ is needed. In particular, conditioning on reaching that stage would require dividing by its probability.

## Three rows from partial evaluations

Write $S_i$ for an incoming witness, $T_i$ for its inner images and $E_i$ for its partial evaluations. Each nonempty $S_1$ row has a nonzero coefficient in its $E_1$ partial except on mass at most $12/Q$. Indeed a nonzero coefficient can be isolated at a Boolean vertex of the four packing and eight position axes. Apply polynomial zero counting to that component with the input fixed before the point is drawn. Charge all 110 rows once. The same argument at the root uses five packing and nine position axes and charges $6\cdot14/Q$ for zero partials. This use of the equality weights follows [Akita, equations (56)–(59)](../refs/akita.pdf#page=41).

* **Rows 12 and 13.** Each $k$ receives at most six nonzero challenge contributions with absolute coefficients at most two. The sum has magnitude at most 12, so the first two of the six base-8 response digits suffice. A position occupied by exactly one block gives a nonzero first digit at big position $6k$ for every legal first challenge. A singleton below 1,366 and one at or above 1,366 activate $S_1$ rows on opposite sides of 32. Their $E_1$ digits occupy 32 small slots per row starting at $12288+32r$. The two bands land in $S_2$ rows 12 and 13.
* To count missing singletons in a band of width $w$, keep the number $a$ of singletons and $b$ of positions used at least twice. A size-$n$ block hitting $i$ singletons, $j$ repeats and $k$ unused positions in the band has multiplicity
$$
 \binom ai\binom bj\binom{w-a-b}k\binom{2560-w}{n-i-j-k}.
$$
  Its next state is $(a-i+k,b+i)$. Sum terminal states with $a=0$ and divide by the product of the six block counts. The sum for widths 1,366 and 1,194 is below $1.13\cdot10^{-15}$. This method avoids any assumption on cancellation between different challenge masks.
* **Row 14.** A label $b\le708$ contributes its entire $T_0$ digit segment, starting at $16768+11b$, to $S_1$ rows 64 through 95. Each $T_0[b]$ is uniform in $R_{2048}$ before observing it. Fix all but one of its distinct A0 reads, whose multiplier is a signed unit. Dependence between blocks does not affect the union charge $6q^{-2048}$. A label $b\ge745$ contributes its $E_0$ segment starting at $15360+\lfloor11b/8\rfloor$ to the same row band. The $E_1$ digits of any occupied row in that band reach $S_2$ row 14. Charge $\binom{36}{6}/\binom{1024}{6}$ for all six labels lying in the gap.

## Row 23 from a fresh A1 slot

For each block, preselect one big slot of $S_1$ belonging to row $61\le r\le68$ and column $h$. Construct the list before drawing the setup, signs or point. The earlier B0 and D0 read sets for label $b$ are
$$
 B_b=\{11(b\bmod128)+d:0\le d<11\},\qquad
 D_b=\{\lfloor(11b+d)/8\rfloor:0\le d<11\}.
$$
Exclude $h<32$ for compression and $h\in B_b\cup D_b$. Of the remaining choices take the lexicographic maximum of (score, column) below.

* A $T_0$ chunk at big position $16768+11b+d$ scores 9. It contains eight consecutive digit planes of width 256. At least four come from one common group of 256 words. The chance they all vanish is at most $(8^7/q)^{256}$ by uniformity of the words and injectivity of their 11-digit coding.
* An $E_0$ chunk at big position $15360+x$ scores the number of digits $d$ for which $\lfloor(11b+d)/8\rfloor=x$. Require score at least six. The partial occupies four base-field words in one 256-word subcolumn. The number of extension elements with the selected digits zero is at most $(8^5)^4$. The root evaluation at carrier zero is a nonconstant polynomial of total degree at most 14. It is zero at one Boolean packing choice and nonzero at another choice isolating a live coefficient. For each target value the equality has probability at most $14/Q$. Charge $14(8^5/q)^4$ per label.

For a selected label to work, require its column $h$ to avoid the B0 and D0 reads of every other label and the union of the 56 A0 positions. This makes the A1 setup at $h$ independent of the construction of $S_1$. Select a working label from addresses alone. The chosen nonzero chunk is a unit of $R_{2048}$ because all its coefficients have absolute value at most four. A zero projection to either degree-1,024 factor would imply $a^2+b^2=0\bmod q$ for each coefficient pair, forcing both integers to vanish. See the [earlier unit calculation](../selectors/openings.md#four-extra-active-s2-rows).

Fix the coins so far and all other setup slots. $T_1[r]$ is uniform by this unit multiplier. Its digits start at small slot $15808+128r$. **Only the first 64 small slots are needed.** They lie in $S_2$ row 23 throughout the allowed range, including $r=68$ where the last 64 slots spill into row 24. Those 64 slots encode the first 1,024 words, so charge $q^{-1024}$ for their disappearance. The [Lean check](Placement.lean) detected and corrected an earlier attempt to include all 128 slots.

## Counting conflicts without assuming independence

There are 791 candidate labels, including 76 with the $T_0$ route. A candidate's conflict set consists of all labels whose B0 or D0 reads include its selected column. For a compatible unordered $j$-tuple of candidates let $h$ count distinct columns and $x,y$ count labels in the union of their conflict sets among candidates and noncandidates respectively. Compatibility requires no selected label in that union. The [histogram](windows.tsv) counts the compatible singles, pairs and triples. It includes 307,185 pairs and 78,160,375 triples. Python independently computes the pair histogram and counts triangles in the compatibility graph.

Condition on $m$ candidates among the six. Expose a uniform subset of $t=\min(3,m)$ of those $m$. Failure of **all** candidates implies failure of the exposed ones. For a particular compatible tuple the ways to complete the six labels with exactly $m$ candidates are
$$
 \binom{791-x-j}{m-j}\binom{233-y}{6-m}.
$$
Multiply by $A(h)=\prod_{n\in(10,10,9,9,9,9)}\binom{2560-h}n/\binom{2560}n$. This factor is unchanged by permutations of the selected labels. Sum over tuples of size $j$ to obtain $M_j(m)$, taking $M_0(m)=\binom{791}m\binom{233}{6-m}$. The probability that the exposed subset contains no success, including the weight of $m$, is
$$
 \frac1{\binom{1024}6}\sum_{j=0}^t(-1)^j
 \frac{\binom tj}{\binom mj}M_j(m).
$$
This is exact inclusion-exclusion on at most three exposed candidates. Summing over $m$ costs about 0.001117885. The [rational calculation](activation.py) adds the singleton, middle-label, digit and zero-event terms before rounding upward to 1,118 ppm. It uses no independence between rank, opening and nonce events.

## A separate slot bound

For any such placement at most $56+6\cdot11+6\cdot3=140$ big slots are occupied by the A0, B0 and D0 reads. The high interval $[320,640)$ therefore has at least 180 untouched big slots in total. This permits complete loss of one row.

For a random placement, [count.py](count.py) counts the uncovered positions in each 64-slot interval separately. It unions every nonempty B0 mask with that label's D0 reads, groups equal masks and uses binomial multiplicities for repeated choices. The remaining D0-only intervals can overlap only their immediate predecessor when ordered by label. The state records whether this predecessor was selected and how many extra addresses lie outside the first union. Complete the labels using the inactive ones. For each block of $n$ digit draws, $r$ uncovered slots fall to $r-j$ with multiplicity $\binom rj\binom{2560-r}{n-j}$. This gives exact per-row probabilities. A union bound over the five rows gives less than $2^{-27}$ for any row retaining fewer than eight big slots, or less than $2^{-31}$ for fewer than two. These are counts of addresses only. [Exact numerators and denominators](counts.jsonl) are saved.
