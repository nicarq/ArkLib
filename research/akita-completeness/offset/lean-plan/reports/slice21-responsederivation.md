Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

PASS

Lean accepted the extended derived model and the transfer: `abortBound_R (W : WireR) (hI : AbortBoundIdeal C1Ideal) : AbortBound (C1DerivedR W)`, with the response offsets o^(2) to o^(5) read from H_off at F_h of each attempt preview. Exit code 0, no `sorry`, axioms only propext, Classical.choice, Quot.sound.

Base dir R = /Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness

## 1. Freshness: no gap in Lemma 1.1
The specification's ordering gives freshness. No error found in Lemma 1.1 or 1.2.
- **Distinct input per attempt.** E6 says the preview absorbs the attempt nonce, then the accepted proof-of-work nonce, and derives o^(h) at F_h. So two previews of one level in one root phase start from the same live prefix and differ at the attempt nonce. Two root phases differ at the fold-0 nonce. Different levels differ in the tag. Lean: `WireR0.sepW`.
- **Not read earlier.** Object 1 at level h is read only by that attempt's preview. The kept attempt's F_h is also the key T_{h+1}, but with level tag h+1 and objects 2 to 4, so it is a different H_off input. Z_q inputs have objects 2 to 7. Lean: `WireR0.sepX`.
- **Key fixed before the read.** A preview prefix reads only Z_q offsets of keys up to E_h and response offsets of lower levels, none of its own level. Lean: `WireR0.winPre_congr`.
- **Masks.** The challenge c_h is an H_FS answer and stays an independent uniform coordinate in the model, so it is independent of the H_off answer at the fresh input.
- **No sampler term for window offsets: confirmed.** E0 maps byte b to b, b mod 32, b mod 64, b mod 64 at L2 to L5. Lean proves these exactly uniform (`bal_setAt`, `byteAt_bal`, `WireR.wbytes_bal`). epsSamp is unchanged at 91,652,480 · (99/2^32)^8.

## 2. Structure
- `DerivedChainModel` expresses the extension without change. `Derive` is the same pair of tables as before; H_off returns a `Chunk 4096` and a window chunk reads its first 4,096 bytes (byte p is byte p mod 4 of word ⌊p/4⌋, little-endian).
- `Deriv.transfer` could not be reused as is: `Deriv` has one offset type and one sampler, and key prefixes read both kinds of offset. I added `XDeriv`, a streams form of the collision step, where the offsets are any function of the streams. It reuses `fibre_adaptive`, `dig_collision_le`, `uPr_param_le_good` and `iterate_fix`. The Z_q sampler step reuses `Deriv.ideal_le` through a dummy `Deriv` (`WireR.d0`) that supplies only the sampler fields and `addr_inj`.
- `Wire` could not be reused whole. Its `len_le` is stated for answers that include ideal response offsets. `WireR0 extends Wire0` adds `wperm`, `pub` and `ctr`; `WireR` adds its own `len_le` on the masked transcript.
- One reinterpretation of a reused field: for r = 2h+1, `body n r` is now the part after `pub n h` (kept attempt nonce and its counter). `pub n h` is inserted at every odd rank, including h = 0 and 1, where it can be empty.

## 3. Theorems Lean accepted (namespace `AkitaOffset`)
Generic:
- `bal_piMap`, `bal_zip`, `bal_keep`, `bal_pi2`, `bal_read`: balanced maps on dependent products and on reads of distinct stream elements.
- `XDeriv.words_fix`: each stream is H_off at the side digest of its key prefix, the prefix computed from the offsets of the streams.
- `XDeriv.transfer`: Pr[X on derived streams] ≤ Pr[X on independent uniform streams] + N²/(2|Dg|).

At C1 (`AkitaOffset.C1`):
- `wsite_total` = 245,760 response offsets; `wchunks_total` = 60 window chunks.
- `byteAt_val`, `red32_val`, `red64_val`: the byte and window rules of E0.
- `bal_setW`: replacing response offsets by window values of uniform bytes leaves the answers uniform.
- `WireR0.waddr_inj`: distinct response offsets read distinct bytes.
- `WireR0.preKX_congr`: a Z_q key prefix reads only earlier Z_q offsets and response offsets of finished levels.
- `WireR.countX`: the prefix closure of all key prefixes has at most 27,651,584 elements.
- `WireR.validX`: the protocol layout satisfies `XDeriv.Valid 27651584`.
- `WireR.zoff_spec`, `WireR.woff_spec`, `WireR.chw_spec`: the derivation rules. Response byte i is byte `wcrd i mod 4096` of H_off(dig(prefix at F_h on its preview), (h, 1, 0, ⌊wcrd i/4096⌋)).
- `WireR.runOn_unread`: the derived run reads no ideal Z_q offset and no ideal response offset.
- `WireR.ideal_le`: on independent uniform chunks, abort ≤ ideal abort + epsSamp.
- `C1DerivedR_ideal`: the ideal part is `C1Ideal`, by `rfl`.
- `transferR_N`: derived abort ≤ ideal abort + epsSamp + 27,651,584²/2^257.
- `hT_R`: the same with epsColl.
- `abortBound_R (W : WireR) (hI : AbortBoundIdeal C1Ideal) : AbortBound (C1DerivedR W)`.
- `WireR.nonempty`: the hypotheses are consistent (toy witness with the LEB128 nonce word).

## 4. Numbers
| Quantity | Lean | Paper |
|---|---|---|
| Response offsets per verification | 245,760 | 245,760 |
| Window chunks | 60 (+168 = 228) | 228 SHAKE calls |
| Digest count N | 256 · 75,246 + 2 · (256 · 4 · 4,096) = 27,651,584 | (a) 50,721,536; (c) 4,465,382,391,808 |
| epsSamp | unchanged | same |
| epsColl | (c), unchanged | (c) |

No slack was used. Lean's N is below (a) because it counts only chains that end at an H_off input: 2 steps per response-reading preview (4,194,304 previews at L2 to L5). Lemma 1.2(a) budgets 5 steps for all 6,291,712 previews.

## 5. Final trust boundary
Fields of `WireR`, universally quantified:
- `Msg`, `nonce` injective, `perm`, `head`, `y0`, `body`: as in the slice 18 report.
- `wperm`: order of response coefficients inside o^(h), any bijection.
- `pub n h`: live absorbs after key E_h and before the attempt nonce.
- `ctr n h k`: the accepted proof-of-work nonce of attempt k as one absorb (K4).
- `len_le`: at most 75,245 non-empty absorbs on the live channel per root phase (Lemma 1.2 steps 1 to 4, from code).

Non-anticipation is enforced by masking (`aM`, `past`), not assumed.

Layout facts built into the definitions rather than proved from code:
- A preview prefix is the live prefix, then the attempt nonce, then one counter absorb (E6, K4).
- All previews of a level start from one live state (E6: a rejected attempt leaves the live d unchanged).
- The fold-0 nonce follows Y_0 in its own absorb.
- Key order is E_h, previews, then T_{h+1}.
- Tag is (h, 1, 0, j) with chunk ⌊i/4096⌋ and byte i mod 4096.
- The preview copies the live d. The side digest is specification only; no F′ code exists.

Outside Lean, as before: the Keccak-to-independent-oracles reduction, adaptive requests, model fidelity, and `AbortBoundIdeal C1Ideal` (hypothesis `hI`).

## 6. Check
- Command, from R: `MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages bash lean-check.sh offset/lean-plan/ResponseDerivation.lean`
- Exit code 0, wall time 16 s, Lean 4.36.0, no errors or warnings.
- All 30 `#print axioms` lines show exactly `[propext, Classical.choice, Quot.sound]`.
- Lines 11 to 4037 of `ResponseDerivation.lean` are byte-identical to `Layout.lean` (`cmp`), copied by `responsederivation/build.sh`. No other file edited; nothing committed.
- Toolchain note: at this pin, `exact` of a `Bal` proof against a stated type over literal `Fin` sizes can hit "maximum recursion depth" when unification is higher-order. Proving the step generically, or using `have h := …` without a type, avoids it.

## 7. Files
- R/offset/lean-plan/ResponseDerivation.lean (5,231 lines, generated)
- R/offset/lean-plan/check-responsederivation.log
- R/offset/lean-plan/responsederivation/build.sh
- R/offset/lean-plan/responsederivation/part0_header.lean
- R/offset/lean-plan/responsederivation/part1_generic.lean
- R/offset/lean-plan/responsederivation/part2_c1.lean
