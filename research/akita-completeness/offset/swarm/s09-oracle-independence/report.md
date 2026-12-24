Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

ISSUES

No break of Theorem F, Theorem 3.10 or Theorem 8.1 found. The stated ground for A2 is wrong in one point and one requirement is missing. Independence does reduce to a single assumption on Keccak-f[1600]. Recommendation: keep the design, change the text.

`report.md` was NOT written: the harness refused the write ("subagents return findings as text"). The full report is below; please save it as `offset/swarm/s09-oracle-independence/report.md`. The scripts and logs are in that folder.

## Issues, one line each
1. **The stated separation from H_FS is false as written** (soundness-final.md P2 lines 285-288, and the G4 paragraphs of both documents: "distinct SHA-3 padding", "neither is the transcript's duplex sponge"). The transcript sponge type computes SHA3-256(T_DIG), a two-block H_dig update and 16,384 bytes of an H_off stream bit for bit [run, `xdom.log` lines 1-3]. spongefish `Keccak` = `DuplexSponge<KeccakF1600, 200, 136>`, zero initial state, no padding, no IV (`suites.rs:32`, `duplex_sponge.rs:167`) [read]. The three are one sponge function on different inputs.
2. **The only separation from H_FS is the 32-byte session identifier, and R1-R10 do not constrain it.** With identifier = T_OFF and 104 chosen instance bytes, the first squeeze is an H_off stream [run, `xdom.log` line 4]. Standalone constants (fc350bc8… for v8, 118c6324… for v9) differ from both tags in byte 0 [run], so standalone C1 is unaffected. Akita also runs on a caller's channel (`proof_stream.rs:253-257`), where the identifier is the caller's. Needs a new R11.
3. **`final_checks.py` part 1 compares the wrong strings for two functions.** The sponge's leading bytes are the derived session identifier, not a domain name; the setup XOF input starts with LE64(6) ‖ "domain" (`akita-types/src/proof/setup.rs:318-321, 368-373`). The conclusion still holds on the real leading bytes [run, `cost_and_prefix.log` part 1].
4. **Functions the model does not list.** SHA3-256 is called untagged on descriptor bytes at 9 sites (`akita-params/src/descriptor_bytes.rs:43`); six encoders read, none starts with T_DIG [read]. SHAKE128 (capacity 256) derives the session identifier (`proof_stream.rs:228-230`) and is outside the theorem below.
5. **Not new to F′.** The published protocol already uses the same three functions: H_FS duplex, H_setup SHAKE256 (`setup.rs:318`), H_o SHA3-256 (`proof_stream/digest.rs:29`) [read]. The paper covers it by "restrictions of the random oracle to … namespaces, which domain separation makes independent" (lines 1957-1958, 3795).
6. **Clone-squeeze without a tag is broken, not just unproved**: a fork at F_h squeezes the proof-of-work check bytes and c_h themselves [read, `duplex_sponge.rs:258-283`].

## Not checked
- The sponge indifferentiability theorem's exact statement and bound (quoted from memory, no network).
- A1 for the transcript sponge: key injectivity given the absorb/squeeze pattern. The duplex does not bind input length: `absorb("abc")` and `absorb("abc"‖0^5)` squeeze the same bytes [run, `xdom.log` line 10].
- The composition step into the paper's extractor, written out [argued only].
- All inputs of the 9 untagged descriptor digests; `keccak256-digests` and `transcript-blake2b` builds; SHAKE128 beyond its constant.
- Designs B and C below are on paper only, not implemented or run.

---

# Full report: s09-oracle-independence

Base commit efbd142fd (branch akita-offset-completeness). Akita 999b59f0b4ba5caa8790d48cb2fd8d14a5e99719. Sources read: `~/.cargo/git/checkouts/akita-deccb47facf8d8da/999b59f`, `~/.cargo/git/checkouts/jolt-bc4943ecdf5f6930/25d87ba/crates/jolt-transcript`, `~/.cargo/registry/src/index.crates.io-1949cf8c6b5b557f/spongefish-0.8.0`.

## 1. The three constructions

All use Keccak-f[1600] on a 200-byte state (bytes 0-135 rate, 136-199 capacity), starting from zero.

| | H_FS | H_dig | H_off |
|---|---|---|---|
| Function | spongefish 0.8.0 `Keccak`, overwrite-mode duplex (`suites.rs:24-32`) | SHA3-256 | SHAKE256 |
| Rate, capacity | 1088, 512 bits | 1088, 512 | 1088, 512 |
| Absorb | writes input over the rate from the current position; permutes when 136 bytes are filled and more follows, or at the next squeeze (`duplex_sponge.rs:230-256`) | XORs padded blocks | same |
| Padding, suffix | none | suffix 01 + pad10*1: 0x06 … 0x80 | suffix 1111 + pad10*1: 0x1F … 0x80 |
| Squeeze | permutes if no unread rate bytes remain, copies rate bytes; a later absorb restarts at position 0 with no permutation (`duplex_sponge.rs:258-283`) | first 32 rate bytes | rate blocks |
| Framing | 32-byte session identifier, then LE64(len) ‖ session bytes (`proof_stream.rs:239-241`), then PROTOCOL_TAG ‖ LE64(len) ‖ descriptor (`262-270`); later messages word-aligned, length-prefixed only where the prover chooses the length (jolt `setup.rs:20-29`) | T_DIG (32 bytes) at creation; T_DIG ‖ d ‖ LE64(\|m\|) ‖ m (≥ 72 bytes) per absorb | T_OFF ‖ d_s ‖ ℓ_s ‖ LE32(j), 84 bytes, one block ending 1F 00^50 80 [run] |
| First 32 bytes | SHAKE128("irtf-cfrg-fiat-shamir/session-id" ‖ 0^136 ‖ session tag)[0:32] (`lib.rs:295-301`; reproduces the jolt known answer [run]) | "akita-pcs/offset-digest/v9" ‖ 0^6 | "akita-pcs/offset-xof/v9" ‖ 0^9 |

## 2. What can be proved

**Path function.** f a permutation of {0,1}^1600, r = 1088, c = 512. For blocks q = (x_1..x_k): s_0 = 0, s_i = f(s_{i−1} ⊕ (x_i ‖ 0^c)), K^f(q) := first r bits of s_k.

**Lemma A (one function) [exact from FIPS 202 and the code; instances run].**
- SHA3-256(M) = K(blocks of M ‖ 06…80)[0:256].
- Block i of SHAKE256(M) = K(blocks of M ‖ 1F…80, then i zero blocks).
- Every byte the duplex squeezes is a byte of K(q) for a path fixed by the calls so far, and x_1 starts with the session identifier. Proof: capacity bytes are never written or read (lines 249-250, 276-278); overwriting rate bytes t with m is XOR of m ⊕ t; the state is zero until the first permutation and `init` absorbs the identifier at position 0 (`334-338`).

**Theorem B [quoted from memory: Bertoni, Daemen, Peeters, Van Assche, "On the indifferentiability of the sponge construction", EUROCRYPT 2008].** For random f the sponge with capacity c is indifferentiable from a random oracle, advantage about N(N+1)/2^(c+1) for N < 2^c permutation calls. Its inputs are block sequences with nonzero last block and its output is an unbounded stream, so K on not-all-zero paths is indifferentiable from a uniform function F on paths, advantage ≤ N(N+1)/2^513.

**Corollary C (independence) [proved here, given A and B].** If the session identifier differs from T_DIG and T_OFF, then with F in place of K:
- H_dig is a uniformly random function on its inputs (padding is injective).
- H_off gives each 84-byte input an independent uniform stream.
- H_dig and H_off paths are disjoint (first blocks differ at byte 17 [run]; SHA3 and SHAKE never share a path, by suffix bits).
- Every transcript-sponge path starts with the session identifier, so H_FS reads only paths outside both sets.
- So H_dig, H_off are independent random oracles, independent of every H_FS answer; likewise against H_setup (first byte 0x06) and H_o. The 12 leading 32-byte strings are pairwise distinct [run, `cost_and_prefix.log` part 1].
- Any single-stage experiment changes by at most N(N+1)/2^513: 2^-385 at N = 2^64, 2^-257 at N = 2^128 [exact].

**Cross-domain collisions.** None between the inputs the protocol uses, given the session-identifier condition. Without it, a real one (issue 2). The raw functions collide everywhere (issue 1).

**What remains an assumption.**
1. Keccak-f[1600] is a public random permutation. This single heuristic replaces "three independent random oracles".
2. A1: the transcript sponge over F is a random oracle on message keys (Chiesa-Orrù, ePrint 2025/536, the paper's [33]) [quoted from memory]. Concerns H_FS alone; not checked.
3. Composition (Maurer-Renner-Holenstein 2004; single-stage only per Ristenpart-Shacham-Shrimpton 2011) [quoted from memory]. Both theorems are single-stage; the simulator becomes part of the prover, which the aux clause allows (paper lines 4765-4767). Not written out [argued].
4. R11: session identifier ∉ {T_DIG, T_OFF}. True for the standalone constants [run].
5. SHAKE128 is outside Theorem B's single capacity; only its constant is used. No use of the prover's private coins found by grep in akita-prover or akita-transcript [read].

## 3. Every place the proofs use independence

| Step | Uses | Under one random oracle with namespaces (design A) |
|---|---|---|
| soundness A2, P2 (G1.2) | H_dig, H_off independent of H_FS | holds by Corollary C |
| P1 (G1.1) | none | unchanged |
| Proposition G1.4 steps 1-6 | aux′ fixed, never reprogrammed; Off does not read J; O′ queries uncounted | unchanged; in the permutation model O′ queries count only in N |
| P15 | H_o vs H_dig tags | holds, distinct 32-byte prefixes [run] |
| P16 | lazy sampling of H_dig, H_off | unchanged |
| 5.3 | holds for every aux′ | unchanged |
| completeness M, M\* | five independent uniform functions | holds for F |
| Lemma 1.1, 1.2 | H_dig uniform on N_d inputs; fresh H_off inputs | unchanged |
| Lemma 3.2, Theorem 3.10 | every oracle table | unchanged |
| Lemma 5.3′ (i)-(iii) | new H_FS and H_off inputs per attempt | holds: distinct H_off inputs are distinct paths, none an H_FS path |
| 256 independent chains | fresh inputs after restart from Σ_0 | unchanged |
| Preview requirements (P2, verdict points 3, 4) | none; copy d with the sponge | unchanged |

## 4. Simpler designs

**Design A: no protocol change.** A2 becomes "two further namespaces of the paper's random oracle". Lemma A shows E0 literally is one function with prefix domain separation. Cost: 0 proof bytes, 0 hash calls, one new requirement R11.

**Design B: drop the digest, key SHAKE256 by the full prefix.**
- The transcript keeps a SHAKE256 absorbing state σ. Creation: absorb T_OFF. Each absorb of m: absorb LE64(|m|) ‖ m. Cloning clones σ.
- X_{s,j} := SHAKE256(T_OFF ‖ enc(π_s) ‖ 0xFF^8 ‖ ℓ_s ‖ LE32(j)) from a copy of σ_s. The marker is never a length, so the input determines (π_s, ℓ_s, j) [exact].
- This is model M_1 of completeness Lemma 1.1 made into the protocol.

| Step | Survives | Modified statement |
|---|---|---|
| G1.1 | yes | "σ absorbs an injective encoding of the absorbed messages" |
| G1.2, A2 | yes | O′ = (H_o, H_off) |
| G1.3, G1.4, P16, 5.4 | yes | unchanged |
| P15 | yes | H_o is SHA3-256, H_off is SHAKE256 |
| 5.3 | yes | completeness term N_d²/2^257 becomes 0 |
| Lemma 1.1 | yes, shorter | step 1 empty, ε_coll := 0 |
| Lemma 1.2 | not needed | the 75,163-byte proof model leaves the bound |
| Lemma 3.2, P1-P3 | yes | "σ" for "d" |
| Lemma 5.3′ | yes | inputs of attempt k are new with no collision event |
| Theorem 8.1 | yes | ε(0) stays below 2^-162.05 (ε_pow dominates) |

Cost [exact, `cost_and_prefix.log` parts 3, 4]: 0 proof bytes. Offsets of one verification: 20,169 permutation calls in E0 as specified (228 chunks, no rejected word), 20,169 to 20,397 in B. Key maintenance: ⌊(72+n)/136⌋ + 1 calls per n-byte absorb in E0 (at least one), (8+n)/136 amortized in B. Price: `accept_toy.py` and `final_checks.py` part 1 implement E0 and must be rewritten and rerun.

**Design C: fork the transcript sponge.** Untagged, it fails (issue 6): o^(h) would be a function of c_h, breaking Lemma 5.3′ (i) and G1.3. Tagged, the offsets are answers of the oracle the extractor reprograms, G1.2 fails as stated, and soundness 5.1 already rejects it (paper line 8875). It would need a new lemma that no offset address is a challenge address; with no padding this depends on the whole absorb/squeeze pattern (at E_h the fork absorbs where the live transcript absorbs v_pub^(h); whether a squeeze separates them was not checked). 0 bytes, no digest, but does not meet the bar.

## 5. Recommendation

**Keep the three-function design (A).** Independence follows from one assumption on the permutation, the paper already assumes the same for its own three functions, and no error term changes. B removes ε_coll = 2^-205.8 and Lemma 1.2, neither binding, at the cost of rewriting the checks; offer it to the author as an option. Do not use C.

## 6. Exact text changes

**soundness-final.md**
1. Replace A2 (line 52 and sub-bullets):
   > **A2.** H_dig and H_off are the restrictions of the paper's random oracle to two further namespaces, as H_setup and H_FS are (lines 1957 to 1958) and as the terminal digest is (line 3795). Namespaces are disjoint input sets, so the restrictions are independent. The soundness proof uses only this independence and holds for every fixed pair (H_dig, H_off). Statements on the completeness side also use that the two are uniformly random.
2. Replace the G4 paragraph (line 55):
   > **Instantiation (G4).** H_FS (spongefish `Keccak`), H_dig (SHA3-256) and H_off (SHAKE256) are one sponge function: Keccak-f[1600], rate 136 bytes, capacity 64 bytes, zero initial state. The duplex has no padding, so SHA-3 padding does not separate it from the other two. They are separated by the first 32 bytes of their input: the session identifier, T_DIG and T_OFF (R11). If Keccak-f[1600] is modelled as a public random permutation, the three are restrictions of one function that is indifferentiable from a random oracle, with advantage at most N(N + 1)/2^513 for N permutation calls (swarm report s09, Corollary C, which quotes the sponge indifferentiability theorem from memory). That the transcript sponge is a random oracle on message keys remains A1. The published protocol makes the same assumption for H_FS, H_setup (SHAKE256) and H_o (SHA3-256).
3. Add after R10:
   > **R11.** The 32-byte session identifier that initializes the transcript sponge MUST differ from T_DIG and T_OFF, and from the first 32 bytes of every other input hashed with SHA3-256 or SHAKE256 by the protocol. The standalone identifier satisfies this. A caller that runs Akita on its own channel MUST check it for its identifier.
4. R2: replace "They are domain-separated by T_DIG and T_OFF" by "They are separated from each other and from H_FS by the first 32 input bytes (T_DIG, T_OFF, session identifier; R11)".
5. P2: replace the three bullets under "The domains really are separate" and the last paragraph:
   > - H_dig and H_off inputs start with T_DIG and T_OFF, and every input of the transcript sponge starts with the session identifier, which differs from both (R11) [computed].
   > - SHA3-256 and SHAKE256 differ in their suffix bits, so they share no input.
   > - The transcript sponge is the same sponge function without padding, so the first item is the whole separation from H_FS.
   >
   > No soundness step uses any distribution of H_dig or H_off (P13). The reduction of this independence to one assumption on Keccak-f[1600] is the instantiation note of Section 0.
6. E0 (line 88), add: "The leading 32 bytes of the real inputs, the derived session identifier, LE64(6) ‖ "domain" … for the setup XOF and the tags of the SHA3-256 digests, are pairwise distinct [computed, swarm s09 `cost_and_prefix.log`]."
7. Theorem F setting (line 236) and assumptions list (line 837): replace the A2 sentence by "A2 is the paper's namespace convention; its instantiation by one sponge function is noted in Section 0 (G4) and needs R11."
8. Section 5.1, clone-squeeze item, add: "An untagged fork at F_h returns the proof-of-work check bytes and c_h themselves."
9. Section 3 table, row Q, add: "In the permutation model their evaluations count in N of the instantiation note only."

**completeness-final.md**
1. Line 12 (M): replace "are independent random oracles (soundness-final.md A1 and A2)" by "are restrictions of one random oracle to disjoint namespaces, hence independent random oracles (soundness-final.md A1 and A2)".
2. Replace line 13 by the instantiation paragraph above, ending: "Completeness is claimed only for requests chosen without oracle access. In the permutation model the bound of Theorem 8.1 gains at most N(N + 1)/2^513, with N the permutation calls of P_256 and the verifier, below 2^-313 for N ≤ 2^100."
3. Section 1.1 Oracles (line 79): replace "The five are independent uniformly random functions" by "The five are restrictions of one uniformly random function to disjoint input sets, so they are independent uniformly random functions".
4. Theorem 8.1 Model (line 535): replace the last two sentences by "H_FS, H_dig and H_off are one Keccak sponge function on inputs separated by their first 32 bytes (soundness-final.md Section 0, G4, and R11). Their independence follows if Keccak-f[1600] is modelled as a random permutation, at a cost of N(N + 1)/2^513. No sponge-state collision term is carried for H_FS, as in the paper."
5. Section 0 table row G4 (line 70) and Section 9 (lines 605-606): replace "Independence … on the strength of domain separation. No indifferentiability or joint domain-separation statement is proved." by "Independence of the three Keccak-based functions is reduced to the random-permutation model for Keccak-f[1600] and R11 (swarm s09). Open: the quoted indifferentiability theorem was not re-derived, and A1 for the transcript sponge is the paper's."
6. Theorem 8.1 Protocol line (line 539): "R1 to R10" becomes "R1 to R11".

## 7. Commands and files

| Command | Exit |
|---|---|
| `cd /tmp/akita-swarm/s09-oracle-independence/xdom && cargo +1.99.1 build --offline -j 4 --release` | 0 |
| `./target/release/xdom > <swarm dir>/xdom.log` (spongefish 0.8.0 checksum 62560b50…, keccak 0.2.2, sha3 0.12.0, shake 0.1.0, as in Akita's Cargo.lock) | 0, 8 PASS |
| `cd <swarm dir> && python3 -I cost_and_prefix.py > cost_and_prefix.log` | 0, 8 PASS |

Swarm dir: `/Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/swarm/s09-oracle-independence/`
- `xdom/` (Cargo.toml, Cargo.lock, `src/main.rs`: the Rust check against the real crates)
- `xdom.log`
- `cost_and_prefix.py`, `cost_and_prefix.log`

Build tree: `/tmp/akita-swarm/s09-oracle-independence/xdom`. No existing file was edited, nothing committed.
