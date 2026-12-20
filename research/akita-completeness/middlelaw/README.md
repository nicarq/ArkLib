# How often do the intermediate ranks prevent comparison?

The [previous L3 estimate](../reverse/README.md) left a probability $ \Pr[R_2\cap G\cap E] $ for six windows. Here $E$ means that at least one of their 36 residual positions fails to qualify for any of the previous twelve-word comparisons. We can now bound this probability **before drawing the setup** for several classes of fixed inputs. The six windows need not use the same argument.

For each admitted root and ordinary query fixed independently of the [ideal shared setup and coins](../historymass/README.md#experiment), mark the windows certified by the tests below. Let $E_{\rm left}$ mean that at least one *unmarked* window has an uncovered residual position. In probability units,
$$
 \Pr[R_2\cap G\cap E]
 \le 2^{-2036}+\Pr[R_2\cap G\cap E_{\rm left}].
$$
The first term pays for all marked windows together. If every window is marked, $E_{\rm left}$ is empty. In general its probability is still open. The bound measures the joint mass of reaching L2 on the earlier good event $G$. It does not require a lower bound on the probability of reaching L2.

## Which inputs qualify?

Number the windows 23 through 28. Each uses a fixed list $I_b$ of earlier images $T_0[i]=M_i U$. The two field factors of the big ring each contribute at most $|I_b|$ to the observation rank $r$. An image is privately variable here if deleting it from the list lowers the rank by one on each factor. The low setup positions are 0 through 255.

Each row of the table is sufficient on its own. Additional tests in the proofs cover cases outside the table.

| Condition | Window 23 | Each of windows 24–28 |
|---|---:|---:|
| [Observation rank](completion.md#near-full-observation-rank), allowing arbitrary linear dependencies | $r\ge145$ of 164 | $r\ge415$ of 420 or $r\ge417$ of 422 |
| [Distinct low positions](completion.md#privately-variable-images) touched by the digit slots of privately variable images | At least 144 | At least 247 |
| Every T0 row in the window selects one setup entry, in [any order with arbitrary repetitions](repeated.md) | Covered | Covered |
| [One chosen earlier product](completion.md#what-one-row-costs) has enough variation left after observing the other images | Use the completion inequality for each target | Same |
| [Selected independent labels](repeated.md#choosing-only-some-images) with other images zero or correlated | Use the two half-windows | Use the live rows |
| [Dense mixtures](repeated.md#dense-linear-combinations-outside-the-chosen-images) in earlier observations | Nine available directions on one half | Up to ten directions before the extra observation |

For example, the repeated-entry result includes $T_0[i]=U_{i\bmod p}$ for every $1\le p\le1024$ and arbitrary assignments $T_0[i]=U_{\pi(i)}$ with $\pi(i)$ any big setup index. It has no minimum rank. The input rows are realizable by putting a coefficient $128^{k\bmod 5}$ at degree zero of root word group $\lfloor k/5\rfloor$ for the chosen index $k$. The [five root digit planes](../reference/profiles.cpp#L36) then select that entry.

The [sparse control](controls.py) activates just the earlier images wholly within four interior rows of each later window. All 448 active images use one shared setup entry. The other 576 rows vanish. The earlier test for a free low tape covers window 23. The selected-column test covers the other five. These are checks on the locations used by the proof. We make no inference about the frequency of a request from examples.

## Two ways to qualify without seeing the target

Use the [notation and model of the earlier tests](../reverse/README.md#tests-before-observing-the-target). Fix the setup-independent early coins including a passing L0 candidate in the one-proposal comparison. Write $L$ for the row space of $z=M[I_b]U$, and $B=B(z)$ for the nine rows that produce the earlier products from the first 256 big entries. Pad $B$ by zero outside these entries. Work in each of the two large fields separately when testing row independence. Write $Z_a$ for the coordinate space of all 64 big entries in target band $a$.

1. **One free component.** A row of $B$ outside the span of the other eight modulo $L+Z_a$ on either sign gives a free component with the others fixed. This is the [one-product test](../reverse/moment.md#smaller-parts-of-the-window). Revealing fewer target entries preserves the free direction.
2. **One extra direction.** For blocks 24–28 let $J$ be the structurally live rows, determined by the nonzero input rows. The empty set gives zero. Otherwise first show that all rows of $B[J]$ are independent modulo $L$ on both signs. Their actual support is then $J$, with $h$ retained halves and full slice rank $1024h$. The corresponding target entries $K$ have rank $8h$. If $Z_K$ is contained in $L$ on both signs, fixing the target leaves the same full product rank. A single product then has a free component. Otherwise choose one coordinate direction $e\in Z_K$ outside $L$ on one such sign **before observing the setup**. It suffices to show the same independence on that sign modulo $L+\langle e\rangle$. Then $e\notin L+\operatorname{span} B$. Thus the intersection of the observation space with $Z_K$ has rank strictly below $8h$ and the [forward test](../reverse/README.md#the-forward-test) applies.

The second argument checks the original space and at most one extra direction per target. It avoids testing independence after exposing a whole band. [preserve and oneExtra](Completion.lean) verify the subspace implication. The fixed earlier partial openings in window 23 use the first argument.

## Size of the exception

The new estimates use only the one-proposal law. Decisions that depend on the fixed request, the input maps or the earlier setup-independent coins are made before seeing $z$. Choose one admissible certificate per window or target, with ties broken by index. No union over the possible choices of a favorable random outcome is implicit in this rule.

* At most $6\cdot11\cdot2\cdot9$ row-completion tests cost less than $2^{-2047}$ each.
* At most $60\cdot2\cdot211\cdot11$ single-slot tests cost less than $2^{-4095}$ each.
* At most $6\cdot11\cdot2$ symbolic minors cost less than $211\cdot11\cdot9\cdot2^{-4095}$ each.

[Exact arithmetic](bounds.py) sums these costs with the existing $251/250$ density comparison for L0 and L1. Earlier exclusions, including the [low-rank pattern inequality](../frequency/argument.md#counting-low-rank-observations), remain in $G$. No conditional uniformity after nonce selection is assumed.

With the [original no-merge prices](../general/README.md#where-the-two-extra-costs-come-from),
$$
 \Pr[H_3]\le0.003941497+2^{-160}
 +\Pr[R_2\cap G\cap E_{\rm left}]+\Delta_{124}
 +\mathbb E[1_{R_2}D_{\rm response}].
$$
This keeps the [73,231-byte profile](../refs/schedule-catalog.tsv#L94). There is no protocol change. Even with all six windows certified, the remaining 124 images and the response cost still require bounds. The general L3 and recursive completeness claims remain open.

## Verification

Run `bash middlelaw/check.sh` from the research directory. [Completion.lean](Completion.lean) and [Middle.lean](Middle.lean) prove the finite counting, transition, subspace, Vandermonde and rank inequalities under explicit hypotheses. [Audit.lean](Audit.lean) prints the [axiom dependencies](axioms.log). The link to the layout, the symbolic matrix argument, and the application to the honest law also use written proofs. This is partial Lean verification.

[The arithmetic log](bounds.log) and [independent checks](controls.log) cover the schedule, all 167,959 cyclic minors up to row and residue choice, small field completions and examples. [The source review](sources.md) identifies the checked revisions, files and Graphify evidence.
