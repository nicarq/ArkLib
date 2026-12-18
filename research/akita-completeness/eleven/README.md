# Eleven shifts suffice for repeated rows

A fixed witness may have 1,024 active rows and only **one** independent setup image. For a matrix that repeats every 16 rows and five columns, the probability of reaching L3 and exhausting its 4,096 coefficient proposals is at most **0.9577%**. The sixteen row types may have arbitrary linear relations. The [direct 30-variable fp32 proof](../refs/schedule-catalog.tsv#L94) remains **73,231 bytes**. All changes concern the analysis.

## Claim and scope

Fix an admitted root and an ordinary query before drawing the [ideal shared setup and independent coins at distinct labels](../overlap/argument.md#statement-and-scope). Use the [corrected radix-eight root response](../reference/README.md#correction-to-the-root-response). The input to the tests is the $1024\times2560$ matrix $M$ of the root's five balanced radix-128 digits in $R_{2048}$. Require every row to be nonzero. Say $M$ has periods $p,d$ when entry $(i,c)$ depends only on $(i\bmod p,c\bmod d)$. The periods need not be minimal.

Let $J$ denote reaching L3 and $H$ exhausting all 4,096 L3 coefficient proposals. Each line bounds $\Pr[J\land H]$ for every fixed input in that line. Rates are upper bounds from a calculation, with no sampling of roots.

| Row period $p$ | Column period $d$ | Additional condition | Bound |
|---|---|---|---:|
| 1, 2 or 4 | 1 through 21 except 11, or 23 | None | **0.8998%** |
| 8 | 1 through 10, or 12 | None | **0.8998%** |
| 8 | 13 | None | **0.9116%** |
| 16 | 1 through 10 | None | **0.9577%** |
| 16 | 5 | Distinct rows up to sign are independent in each big field | **0.9116%** |

For the last line, take one representative per class under exact equality or negation. The line covers all 65,536 sign words on a single nonzero row repeated every five columns, whenever the resulting root digits are admitted. Of these, 256 repeat every eight rows and get the stronger bound on the second line. For a rank-one example outside this signed test, take the constant polynomials
$$
 M[i,c]=(1+(i\bmod16))\,{\bf1}_{5\mid c}.
$$
These are valid low limbs with the other four limbs zero. Every root image is a known multiple of one polynomial. [The pinned replay](history.log) checks that example in both big fields. It tests the wiring and ranks for one tape.

The [earlier local test](../localspan/examples.md#a-layout-that-fails) needed 43 independent late rows. All these templates have at most eleven. The [older five-column result](../shiftprice/README.md#statement) already covered some cases, including constant and alternating rows, under different activity and rank assumptions. Its sharper numbers still apply where available. The gain here is the absence of a lower bound on the rank of the row types, including at period sixteen.

## How the argument works

1. [Each eleven-slot orbit retains ten directions](compression.md#one-uniform-image-per-orbit). A missing direction would force all eight low digits in 256 independent words of **one** active image into a five-value alphabet. Other images can be completely determined by that same image.
2. [Choose two compression bands](compression.md#choosing-the-pair) using the rank of the earlier response. Two unused setup directions per field make the two bounds overlap. This step allows arbitrary column placements subject to the [activity and tail hypotheses](compression.md#experiment). The subsequent steps need further conditions.
3. [Correct the final four outputs](correction.md). In two regions the initial count loses all twenty binary positions. Comparing cyclic differences modulo constants leaves at most three lost directions per big field. That fits the existing price for 23 coordinates at a time.
4. [Carry the comparisons through the moment calculation](correction.md#probability-and-prices). The observations used for each comparison depend on what it measures. No step assumes independence among four outputs or among overlapping windows.

## Less regular columns

The [local equalities](correction.md#local-equalities-instead-of-a-global-period) allow up to **1,500** column classes when $p\le4$, **900** at $p=8$ and **720** at $p=16$. This counts equivalence classes before imposing admission, activity, tail span and marks. The proof does not require a global column period for these cases.

Use the table below when the tests give the indicated comparison width. Among rows $\{0\}\cup[4,60)$ mark $r$ if some nonzero column $c$ has $[6c,6c+6)\subset[256r,256(r+1))$. Every globally periodic input in the first table has all 57 marks, a nonzero column in $[43,170)$ and scalar tail repair. Indeed each row contains 42 complete column groups, and the tail repeats every column class.

| Width | All 57 marks | At most one missing | At most two missing |
|---|---:|---:|---:|
| 128 | 0.8998% | 0.9232% | 0.9567% |
| 64 | 0.9116% | 0.9353% | 0.9691% |
| 23 | 0.9577% | 0.9823% | 1.0173% |

The argument leaves open arbitrary placements of the root, arrival probabilities, the law of the accepted L3 witness, L4 and the distribution under a concrete seed expander. A joint bound at one level alone cannot settle overall completeness.

## Verification

Run `bash eleven/replay.sh` in the private archive with Lean 4.36 and built Mathlib packages, Python 3.10 or later and a C++17 compiler. Set `MATHLIB_PACKAGES` if needed. The option `--local` runs the new steps only. The full replay also regenerates the predecessor calculations.

* [Twenty supporting Lean results](Eleven.lean) cover the digit range, determinant budgets, cyclic sums, dimensions, correction and arithmetic margins. See [the axiom audit](axioms.log). The full probability argument, field reductions and protocol composition remain written mathematics with executable checks.
* [Exact budgets](account.log) cover all dual support patterns. [Address tests](geometry.log) and [independent elimination](audit.log) cover the short-period comparisons. [The 40 traces](quotient.log) have [313 independently checked rank steps](coordinates.log). [The signed check](selectors.log) enumerates every 16-bit word of exact period sixteen.
* [The reference test](physical.cpp) recomputes image digits, checks the ten directions and measures the ranks in the four correction regions. It uses the pinned setup and the existing digit order.

## What the literature supplied

The [IACR Graphify record](graph.json) gives the queries, claim identifiers and PDF digests for these leads. The probability bounds here come from the arguments above.

* [Cauchyproofs](https://eprint.iacr.org/2025/038), [page 12](http://192.168.1.112:8765/v1/papers/2025/038/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=12), uses a circulant factor in a structured matrix. Here the eleven shifts let us work in each cyclic orbit separately.
* [Finite-Field Arithmetic in CKKS](https://eprint.iacr.org/2026/1102), [section 4.2](http://192.168.1.112:8765/v1/papers/2026/1102/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=11), compares coefficient and root evaluations. We use the integer determinant to justify when a missing mode over the finite field forces equal small coefficients.
* [Dynamic Participant Updates to Access and Adversary Structures for Ideal Secret Sharing Schemes Based on Linear Codes](https://eprint.iacr.org/2026/2086), [page 15](http://192.168.1.112:8765/v1/papers/2026/2086/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=15), uses shortening at a set of coordinates. The relevant dimension here is what remains visible on twenty target positions after forcing a row combination to vanish on every available correction position.
