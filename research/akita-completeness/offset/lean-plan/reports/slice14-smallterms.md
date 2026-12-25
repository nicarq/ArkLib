Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

PASS

Lean accepted both row predicates exactly as `Model.lean` states them, `C1.RowPow (Real.exp (-128))` and `C1.RowDelta 0.000000000001`, plus the M_0 = 0 facts. No error found in Section 6 of the paper proof, and no mismatch in the search budget.

**Search budget: model, paper and code agree**
- **Code** (jolt-transcript at rev 25d87ba, the rev pinned in Akita 999b59f0's `Cargo.lock`, `src/pow.rs`): `search` scans nonces `0..=last_nonce` with `last_nonce = u64::MAX >> (57 - bits) = 2^(bits+7) - 1`; `accepts` squeezes 8 check bytes, reads them as a little-endian u64 and requires the low `bits` bits to be zero; `SpongePow::new` allows `1 <= bits <= 57`.
- **Akita constants** (`crates/akita-transcript/src/grinding.rs`): slack 7, max 57, 8 check bytes.
- **Paper proof** (Section 6.4, K3): 2^(g+7) counters, pass probability 2^-g.
- **Model**: `Search g := Fin (2^(g+7)) → Fin (2^64)`, `searchOK g a := ∃ c, (a c).val % 2^g = 0`. Same count, same condition.
- **Not read**: Akita's own wrapper around the search (`proof_stream.rs:985-1000`). I relied on K3's citation for that.
- **Pool rule** (K1): I also compared `poolCands` with `pool_bytes` in `challenge.rs` (R = 25, least k with (k+1)(R−L) ≥ 161, rounded to an even candidate count). They agree for the nine lengths at C1.

**Theorems Lean accepted** (namespace `AkitaOffset.C1`)
- `search_fail_le (g) (hg : g ≤ 64) : uPr (Search g) (fun a => ¬ searchOK g a) ≤ (1 - 1/2^g)^(2^(g+7))` — the exact failure bound of one search.
- `exhaust_le_exp (g) : (1 - 1/2^g)^(2^(g+7)) ≤ Real.exp (-128)` — by 1 − x ≤ e^-x.
- `rowPow : RowPow (Real.exp (-128))` — Section 6.4; holds for every g ≤ 64, wider than the 1..57 the predicate asks.
- `rej_le (n r)` — at least r of n uniform 32-bit candidates are ≥ q with probability at most C(n,r)·(99/2^32)^r.
- `pool_fail_le (len) : uPr (PoolAns len) (¬ poolOK len ·) ≤ poolBound len` — Section 6.1 for every length, with `poolBound len = C(B, B+1−4len)·(99/2^32)^(B+1−4len)` and B = `poolCands len`.
- `poolBound_le` — `poolBound len ≤ 2^-161` for the nine lengths 1, 2, 4, 5, 17, 18, 20, 22, 26; `sites_len` shows every site has one of them.
- `zeroRun_le (n k m)` — m prescribed accepted candidates are all zero with probability at most q^-m. This is the exact conditional uniformity of accepted values, not a union bound.
- `site_le (len) (E)` — one site: pool runs out, or (if E) one of its `len` elements is zero, at most `poolBound len + len/q^4`.
- `eorLen_total` — the tensor-factor elements of a phase number 94.
- `frontZF_le : uPr Front frontZF ≤ 94 / q^4 + 498 * (1/2)^161` — the δ row in the paper's form, with M_1 = 498.
- `rowDelta : RowDelta 0.000000000001`.
- `sites_zero : sites 0 = []`, `M0_eq_zero : (sites 0).length = 0`, `block_zero (f) : block 0 f = .ok ()` — no field message and no search before fold 0's attempts.
- `abort_inclusion (x g ω) : C1Ideal.run x g ω = none → C1Spec.Pow x g 256 ω ∨ ∀ n, C1Spec.chain x g (ω n) = .fail` — Lemma 4.1 at C1 with no third (Pre) event.
- `abortBoundIdeal_of_eleven_rows` — the model's assembly with δ and PoW discharged: the eleven remaining rows give `AbortBoundIdeal C1Ideal`.

**Numbers proved against the paper**

| Term | Paper | Lean |
|---|---|---|
| Per-search failure | (1 − 2^-g)^(2^(g+7)) ≤ e^-128, g in 1..57 | the same, for g ≤ 64 |
| Pool failure per message | ≤ 2^-161 | ≤ 2^-161 at the nine C1 lengths (actual values 2^-220.6 to 2^-186.0, computed outside Lean) |
| δ | 94/q^4 + M_1·2^-161, row value 10^-12 | 94/q^4 + 498·2^-161 (about 2.8·10^-37), then ≤ 10^-12 |
| Pr[Pre] | M_0·2^-161 = 0 | no Pre event in the inclusion; block 0 has no site |

No slack was used.

**Choices and limits**
- **Section 6.1 is proved for C1's lengths only.** The paper claims 2^-161 for every admissible length; Lean has the general binomial bound (`pool_fail_le`) but evaluates it only at the nine lengths the model's sites use. That is all `RowDelta` needs.
- **Rounded pool.** The model rounds the pool to an even count, so failure needs 9 rejections at every C1 length. Lean bounds that exact event.
- **Meaning of "Pre contributes nothing".** The model's `Pre` type still holds setup scalars and the E_0 offsets, and the run reads them through the request's maps. What Lean confirms is that no failure event sits before the root loop, not that the run is independent of `Pre`.
- **Short-pool default.** `poolElt` returns 0 when the pool is short, so `tensorZero` can hold spuriously; this is always inside `¬ poolOK`, so the bound is unaffected.

**What the slice still needs**
Nothing for these two rows. The link from the model's site list (498 sites, their lengths and targets, the 94 EOR elements) to the code's plan remains the trust-boundary premise K1 to K5.

**Check**
- Command, from `research/akita-completeness/`: `MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages bash lean-check.sh offset/lean-plan/SmallTerms.lean` (wrapped by `offset/lean-plan/smallterms/check.sh`).
- Exit code 0, wall time 15 s. No `sorry`, `axiom`, `native_decide` or `ofReduceBool`.
- All 21 `#print axioms` lines (11 from the model, 10 new) print exactly `[propext, Classical.choice, Quot.sound]`. The new ten: `search_fail_le`, `rowPow`, `pool_fail_le`, `zeroRun_le`, `site_le`, `frontZF_le`, `rowDelta`, `block_zero`, `abort_inclusion`, `abortBoundIdeal_of_eleven_rows`.

**File layout**
`SmallTerms.lean` is `Model.lean` verbatim (first 2,572 lines, checked identical with `cmp`) followed by `smallterms/part_small.lean` (561 lines), assembled by `smallterms/build.sh`. I copied the whole model rather than a few definitions because the M_0 statements need `C1Spec` and `C1Ideal`. Edit the part file, not `SmallTerms.lean`; the assembly slice can append the part to `Model.lean` unchanged.

Files are in `/Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/lean-plan/`:
- `SmallTerms.lean`
- `check-smallterms.log`
- `smallterms/part_small.lean`
- `smallterms/build.sh`
- `smallterms/check.sh`
