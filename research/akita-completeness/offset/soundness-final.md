# Edited Akita at configuration C1: final soundness

**Verdict: PROVED, as a specification, for the direct fp32 schedule, relative to the paper's quoted results and the stated model.**

Twenty independent workers reviewed, attacked, machine-checked and partly implemented the two proofs (`swarm/`). No theorem broke. Section 11.1 lists which report checked what in this document. The end-to-end referee (swarm s06) found no soundness break and required five changes before signing Theorem F. All of them are applied in this revision (change note below). The revised text has not been read again by that referee.

The edit consists of variant Q (inner offsets), variant F′ (response offsets) and, from the revision of 25 December 2026, the exact challenge filter at L4, L5 and T (E7), under requirements R1 to R12. With it, the fp32_dense direct schedule at configuration C1 is knowledge sound, and its knowledge-error bound is, term for term, the paper's bound evaluated on the published row (the fp32_dense catalog row at 999b59f0, Section 0). That bound is the paper's (210) plus the paper's terminal-digest term (213), with:

- ε_int(sch) = 2^−114.48 (between 2^−114.4809 and 2^−114.4793; the ends differ only in |C^acc| at L4, L5 and T). With the exact filter the three fold terms at L4, L5 and T are evaluated on the exact family, which contains the published one, so each is at most the published term and the bracket is unchanged;
- the 35 Module-SIS instances of the published row, the weakest at the code's table floor of 169.070 bits, which is a lower bound;
- a side-digest collision term of 0.

Closing the gaps changed the specification in three places:

1. **Offset derivation.** It is a side digest of the absorbed messages plus a domain-separated XOF, with a capped, total Z_q sampler.
2. **Norm-check convention.** The binding (92) stays unshifted, and the verifier subtracts õ(r_virt) at the leaf of (90) only.
3. **Fiat-Shamir profile.** The declared profile is (λ_FS, Q_max) = (50, 2^64). Q_max = 2^42 is not admissible under the code-only count of honest queries.

A fourth change came from the completeness side on 25 December 2026:

4. **Challenge filter.** At L4, L5 and T a candidate is accepted exactly when its operator norm is at most 13 (E7, R12). This replaces the fixed-point predicate of the code, which rejects candidates it cannot decide. Soundness survives with no new error term and no changed constant (referee read s23, verdict "sound with changes"; the changes are the text of this revision).

**What is and is not implemented** (details in Section 11.3). Two independent implementations at revision 999b59f0 run the side digest, the offset oracle, the response offsets at L2 to L5 with the verifier's subtraction, and PROTOCOL_VERSION 9: prove and verify at 30 variables on the catalog row, one arm with a hand-edited L5 cap and the other without it. A third patch, on top of the second arm, adds the inner offsets of variant Q and runs the edit without the exact filter as one piece [run: s22]. Not implemented in any arm: the exact challenge filter, the restart on a zero tensor factor, the schedule-digest binding in a real format, and C1 through the planner. The edit with the exact filter has never run.

This document replaces [soundness.md](soundness.md) and [soundness-fprime.md](soundness-fprime.md) for the direct schedule. It answers the gaps G1 to G3 and the wrong statements W1 to W3 of [referee-soundness.md](referee-soundness.md). Sections 1 and 2 are the normative specification of the edit for this document and for [completeness-final.md](completeness-final.md).

**Change note (merge of the swarm reports, 2026-12-24).** Theorem, proposition and step numbers are unchanged. What changed:

| Change | Where | Source |
|---|---|---|
| The side digest oracle is now H_side with tag T_SIDE (tag bytes unchanged). H_dig now means only the paper's terminal digest oracle, which earlier versions called H_o | whole document | s06 change 1, s08 I7, s17 I4 |
| "C1" alone means the configuration. The paper's condition is written "condition C1 of Definition 9.2" | Sections 4, 6.4, 10 | s06, s20 B18 |
| The left side of (F) is the probability that the verifier accepts and the extractor returns no witness. It was κ(P*, E), which is a different quantity. The theorem now names the relation | Theorem F | s06 change 2 |
| A2 names H_setup and H_dig, and is stated as the paper's namespace convention. The instantiation note (G4) is rewritten: the three functions are one sponge function, separated by the first 32 input bytes | Section 0, P2 | s06 change 5, s08 I3, s09, s17 I1 |
| New requirement R11 on the session identifier | Section 2 | s09, s17 |
| The digest unit is defined (one step per non-empty absorb call, absorbed form, empty absorb, preview and commit, search copies). The offset address is closed except for the coordinate order inside an inner-offset site | E0, E1, Section 2.1 | s03 O1 to O12, s17 I3, s20 B5, B10 to B16 |
| New E6: admission, previews and the restart policy, which earlier stood only in completeness-final.md | Section 1 | s20 B5, B6 |
| R8 says which value each test reads. R10 separates the verifier's nonce width from the prover's policy | Section 2 | s20 B3, B4 |
| m_τ in (125′) is pinned to code terms | E4 | s01, s02, s20 B20 |
| The row K_2 ξ_2 = p is the last relation of (47), not (48) | E3, P5 | s20 B1 |
| P5 step 3, P15, the label of P14 and the opening of Section 4 are corrected | Section 4 | s06 changes 3, 4, 6 |
| Lemma 10.34 is no longer listed as quoted | Section 11 | s08 I1 |
| ε_int is given term by term. |C^acc| is the sampled family. (211) is given with and without work-predicate credit | P17, Section 7 | s07 |
| E_plan = 1,715 replaces the cited bound | A4, P19, Section 7.1 | s12 |
| Size and security wording | Sections 0, 3, 9 | s14 |
| New Section 13: findings about the paper and the code for the author | Section 13 | coordinator decision D18 |

**Change note (Lean slices, exact filter and inner-offset implementation, 2026-12-25).** Theorem, proposition and step numbers are unchanged. `fixes-final/CHANGES-2.md` lists every change with its reason.

| Change | Where | Source |
|---|---|---|
| The exact challenge filter is part of the edit: new E7 and new R12; R10 binds the filter definition | header, Section 0 (Names), Sections 1 and 2, Theorem F setting | s23; lean-plan slice17 |
| E1 and E2 of Definition 9.2 are re-checked for the exact family; the fold terms of ε_int at L4, L5 and T are at most the published ones | Section 3 table, P14, P17 | s23 |
| The radii 64·13²·S_max use only ρ(c) ≤ 13, which the exact filter gives by definition | P18, Section 9 | s23 |
| New trust premise: the implemented predicate equals {ρ ≤ 13} on the shell. The separation bound is argued, not in Lean | Section 11 | s23 |
| New finding 9: three different accepted families (paper, code, code header) | Section 13 | s23 |
| O10 is closed: the coordinate order inside each inner-offset site is fixed. Two more specification choices are fixed: the own-group rule and the challenge and basis of row (102') | R3, Section 2.1 | s22, `o10-formulas.txt` |
| The inner offsets run in code; sizes, verify time and the triggers not implemented | header, Section 0, Section 11.3 | s22 |

## 0. Scope, model, labels

**Schedule.**
- fp32_dense, direct, final 30:1.
- q = 2^32 − 99 = 4,294,967,197 and E = F_{q^4}, so log2|E| = 127.99999987.
- Levels: L0 and L1 use coefficient packing with QuotientLift, d_A = 2048. L2 to L5 use evaluation trace with ReducedEvaluation, d = 128. T is the terminal.
- Proof size. The edit adds no message and leaves the planner maximum (73,231 bytes, the catalog row at 999b59f0) and the parser bound (75,163) unchanged. The first measurements had the response offsets only. Measured on six non-zero inputs over the two arms, proofs are about 70,750 bytes with or without the response offsets: 70,715 to 70,788 bytes unedited and 70,712 to 70,760 edited, each input moving by −32 to +31 bytes [run: s01, s02]. Proofs with the full edit, inner offsets included, are now measured [run: s22]: 70,726, 70,767, 70,727 and 70,758 bytes on random seed 1, random seed 2, the all-zero input and dig64, against 70,788, 70,757, 68,507 and 70,715 unedited. On the three non-zero inputs the full edit moves the size by −62, +10 and +43 bytes. So the inner offsets leave the typical size unchanged, as the wire format predicts (offsets are never sent, and the maximum 73,231 is a bound for any terminal response under the cap). An input whose unedited proof is unusually short loses that: the all-zero input has an unedited baseline of 68,505 bytes in arm A and 68,507 in arm B, and 70,730 bytes with the response offsets in both [run: s01, s02, s14]; with the full edit it has 70,727 bytes, 2,220 above its baseline [run: s22]. The length also moves by a few tens of bytes with the kept nonces, which are LEB128-coded: 70,751 bytes unforced, 70,780 after one forced restart and 70,743 after three, on the unedited protocol [run: s04]. 73,231 is the planner figure of the catalog row and a maximum over proofs that pass the terminal cap. It is not a figure of the paper, whose tables list 61.0 KB for a different schedule (lines 7215 and 11044).

**Published.** The *published row* is the catalog row `artifacts/schedules/fp32_dense.aks` at revision 999b59f0. "Published", said of caps, a plan, instances, alphabets, an interval, a prover, a verifier or the protocol, means the unedited protocol on that row, as the code at that revision runs it. It never means a statement of the paper: a formula, bound, lemma, bad set or argument of the paper is called "the paper's". The paper's own tables list a different schedule (Proof size, above).

**C1** is the configuration. It keeps the published caps and multiplies only the L5 cap by 1.1, rounded up: ⌈1.1 × 1,457,283,367⌉ = 1,603,011,704 [computed, part 6].

| Level | C1 cap S_max |
|---|---:|
| L4 | 776,026,197 |
| L5 | 1,603,011,704 |
| T | 1,135,350,370 |

The schedule has:
- no setup-offloaded edge: `root_accumulated_setup_prefix_len: 0`, no precommitted groups, `recursive_stage3=[0,0,0,0,0]`;
- no chunking: `num_chunks: 1` at every fold in `pricing/security_published.txt`;
- one polynomial and one opening claim (`num_polynomials: 1`, so Λ = 1).

**Sources.**
- The paper is `refs/akita.txt`; line numbers refer to it.
- Code references are to the sources of revision 999b59f0b4ba5caa8790d48cb2fd8d14a5e99719, as in the pristine checkout `~/.cargo/git/checkouts/akita-deccb47facf8d8da/999b59f`, whose tracked sources are those of HEAD in `/tmp/akita-w2/akita`. The code citations of this document were read. The swarm additionally built and ran that revision, unedited and with parts of the edit (Section 11.3).
- The planner figures (proof size, caps, MSIS bits, the C1 plan) come from `/tmp/akita-w2/akita` at that revision plus the archived patch `pricing/planner-probe.patch` (7 files, +217 −16), not from the bare revision. The patch adds a probe and flag-gated planner variants, and its one live change, a cap multiplier, is neutral at factor 1.0. At factor 1.0 the patched planner reproduces the schedule rows of the committed artifact exactly (completeness-final.md Section 1.3; `fixes-final/code_facts.log` part 6). A build of the unpatched revision gives identical published, plan and fixed outputs [run: s14]. C1 itself cannot be produced from the bare revision, which has no cap multiplier.
- The edit as a whole is not implemented: the exact filter of E7 exists in no code. The rest of the edit runs as one piece in one patch [run: s22]. A code reference supports the unedited protocol that the edit inherits, unless it cites a swarm run. A citation of the code's challenge filter supports the pool structure only, not the acceptance predicate.

**Numbering.**
- The brief's "Theorems 10.16/10.17" are Definitions 10.15 and 10.16 and Theorem 10.17 in `refs/akita.txt`.
- The brief's "Lemma 10.45, terminal digest" is Lemma 10.47 there, with equations (212) and (213). Theorem 10.45 is the composition with an application segment.

**Names.**
- H_side is the side digest oracle of the edit (SHA3-256 under the tag T_SIDE). H_off is the offset oracle (SHAKE256 under the tag T_OFF).
- H_dig is the paper's terminal digest oracle (lines 3794 to 3796), written H_o with o = dig in Lemma 10.47. ε_dig(Q, Q_dig) of (213) belongs to it. H_dig never means the side digest.
- C1 is the configuration above. The paper's compatibility condition is written "condition C1 of Definition 9.2".
- E0 to E7 are the sections of the specification. The paper's extraction conditions E1 to E3 of Definition 9.2 appear only in the table of P14, where they are marked.
- F′ is the response-offset variant. "The edit" is variant Q plus F′ plus the exact challenge filter of E7, under R1 to R12. P_256 is the prover's restart policy (E6).
- ρ(c) = max_ω |c(ω)| over the roots ω of X^128 + 1 is the operator norm of multiplication by c, the paper's ‖c‖_mul,2. The shell is the set of ternary c ∈ Z[X]/(X^128 + 1) with exactly 31 nonzero coefficients. The *exact family* is {c in the shell : ρ(c) ≤ 13}. The *published family* is what the code's fixed-point predicate accepts.

**Model.**
- **A1 (the paper's).** H_FS is a classical random oracle on message keys, and the duplex-sponge transcript is modelled as in Section 10.1. H_setup is the domain-separated setup oracle (lines 1957 to 1959), and the terminal digest oracle H_dig is that of Lemma 10.47.
- **A2.** H_side and H_off are the restrictions of the paper's random oracle to two further namespaces, as H_setup and H_FS are (lines 1957 to 1958) and as the terminal digest H_dig is (line 3795). Namespaces are disjoint input sets, so the restrictions are independent: H_side and H_off are drawn independently of H_FS, of H_setup (hence of the setup S) and of H_dig.
  - The soundness proof uses only this independence. It holds for every fixed pair (H_side, H_off).
  - Statements on the completeness side also use that the two are uniformly random.
- **Instantiation (G4).** H_FS (spongefish `Keccak`), H_side (SHA3-256) and H_off (SHAKE256) are one sponge function: Keccak-f[1600], rate 136 bytes, capacity 64 bytes, zero initial state. The duplex has no padding, so SHA-3 padding does not separate it from the other two. They are separated by the first 32 bytes of their input: the session identifier, T_SIDE and T_OFF (R11) [run: s09 `xdom.log`, s17 `sponge_domains.log`; computed, part 1].
  - If Keccak-f[1600] is modelled as a public random permutation, the three are restrictions of one function that is indifferentiable from a random oracle, with advantage at most N(N + 1)/2^513 for N permutation calls (swarm report s09, Corollary C). That corollary quotes the sponge indifferentiability theorem from memory. It was not re-derived, and the composition into the paper's extractor is argued there and not written out.
  - That the transcript sponge is a random oracle on message keys remains A1.
  - The published protocol makes the same assumption for H_FS, H_setup (SHAKE256) and H_dig (SHA3-256). The edit adds two namespaces and no new kind of assumption.
  - Not covered by the note: SHA3-256 is also called untagged on descriptor bytes at 9 sites, none of whose inputs starts with T_SIDE, and SHAKE128 derives the session identifier [read: s09]. No term for sponge-state collisions of H_FS is carried, as in the paper.
  - Soundness uses only the independence: (F) holds for every fixed pair (H_side, H_off). The random-oracle modelling of H_side and H_off, and the restriction on how requests are chosen, belong to the completeness statement.
- **A3.** Ordinary Module-SIS is hard at the planner's estimates for every instance in I(sch).
- **A4.** These inputs are used only for the admissibility condition S2, not by the soundness proof (Definition 9.2, lines 4021 to 4022). They are the honest-count inputs: 498 once-only proof-of-work sites [run: s04, s12], k_g = 1, and E_plan = 1,715, the expanded query count of C1's plan, which equals the published row's plan run for run [run: s12]. The code guarantees only E_plan < 2^32.
- **Fold-challenge stage.** Theorem F is stated in the paper's model of the fold-challenge stage: separately indexed coordinate streams (extraction condition E2 of Definition 9.2, Lemma 10.2, lines 4277 to 4283). The code at 999b59f0 draws a fold group's challenges from one squeezed message. This mismatch is inherited by the published protocol and the edit alike (P14, Section 13).

**Labels.**
- **[proved here]**: the proof is in this document, and the scripts check it where they can.
- **[quoted: result; hypotheses checked]**: a paper result used as stated, after checking the hypotheses that the edit touches.
- **[computed]**: produced by `soundness-final/final_checks.py` (88 checks, exit 0) or by a script named on the spot.
- **[assumed: A_i]**: part of the model.
- **[read]**: a statement read from the paper's text or from the code, used for context and not as a proof step.
- **[Lean: theorem]**: machine-checked in the Lean file named in Section 11.2.
- **[run: swarm id]**, **[exact: swarm id]**, **[argued: swarm id]**: a result of the named swarm report, with that report's own label: executed, computed exactly, or reasoned without a computation.

## 1. Specification of the edited protocol

Sections 1 and 2 are normative for this document and for completeness-final.md. What they leave open is listed in Section 2.1.

### E0. Offset oracle

**Side digest (H_side).**
- The transcript sponge object keeps a 32-byte value d next to its sponge state. On creation it sets d := SHA3-256(T_SIDE).
- **Digest unit.** One digest step is made per call of the sponge's `absorb` with a non-empty input:

  d := SHA3-256(T_SIDE ‖ d ‖ LE64(|m|) ‖ m).

  - m is that call's whole input in absorbed form: the wire bytes zero-padded to a multiple of 8 bytes (`WORD_BYTES = 8`, `proof_stream.rs:87, 446-450`). |m| is the byte length after padding.
  - This includes the absorbs that spongefish makes when the transcript is created (session identifier, instance). It covers the protocol and session tags, the schedule digest, the statement, every proof message, every fold attempt nonce and every accepted proof-of-work nonce.
  - An absorb with empty input does not change d. In particular the empty absorb that `FoldWork::commit` makes on the live sponge (`proof_stream.rs:941-949`) leaves no trace in d.
- Nothing else changes d: not a squeeze, not a challenge value, not the 8 proof-of-work check bytes. An unaccepted proof-of-work candidate never enters the live d or a preview's d.
- **Same calls on both sides.** Prover and verifier MUST make the same absorb calls with the same boundaries. The sponge does not see call boundaries or empty absorbs, but d does: one input absorbed whole, in two parts, or in two parts with an empty absorb between them gives one challenge and three values of d [run: s03, s17; computed, part 1]. The requirement holds because the message encoding of the transcript layer fixes the calls (`jolt-transcript/src/setup.rs:21-24`) [read: s17, which did not verify it for every Akita message]. In both implementation arms the prover and the verifier reach the same d at L2 to L5 on every 30-variable run [run: s01, s02].
- **Copies.** Copying the sponge object copies d.
  - `FoldPreview::new` copies the live sponge into a fresh detached channel for each attempt (`proof_stream.rs:960-975`, copy at 967), so each attempt has its own d.
  - `FoldWork::commit` (`proof_stream.rs:935-951`) MUST install the preview's d together with the preview's sponge.
- **Proof-of-work search copies.** d may live inside the sponge object. The proof-of-work search then evaluates H_side once per candidate on a copy that is discarded (jolt-transcript `prover.rs:136-143` copies the sponge and absorbs each candidate; `grind` calls it at 145-164). This does not change any value of d: the live d and the preview's d see only the accepted nonce. An implementation MAY skip the digest step on search copies. The two choices differ only in the number of H_side evaluations (Section 5.3).
- d continues to step on every absorb after F_5, through the terminal. Nothing reads it there.
- Prover and verifier each maintain d. It is never sent and never absorbed into the sponge.
- T_SIDE := protocol_tag("akita-pcs/offset-digest/v9"). `protocol_tag` zero-pads a name to 32 bytes (`jolt-transcript/src/codec.rs:35`). Tag names contain no NUL byte.
- H_side is SHA3-256 of FIPS 202, whatever digest hash the build selects for other purposes.
- The input set of H_side is not prefix-free: T_SIDE prefixes every step input. No step uses prefix-freeness. The two kinds of input differ in length (32 bytes against at least 72) [exact: s03].
- In spongefish 0.8.0 a verifier can read the sponge object, and so d, only with the feature `yolocrypto`. The alternative is a wrapper channel that mirrors every absorb [read: s01, s02]. Either realization satisfies this section.

**Derivation (H_off).**
- A site s is one (key, level, object, group). It has:
  - a digest value d_s, which is d at the site's key (E1);
  - a 16-byte tag ℓ_s = LE32(level) ‖ LE32(object) ‖ LE32(group) ‖ 0^4, where the objects are resp 1, t 2, F1 3, F2 4, e 5, H1 6 and H2 7.
- **Level field.** ℓ_s carries the level of the object: h for u_t, u_F1 and u_F2 of C_{W,h} (key F_{h−1}), h for u_e, u_H1 and u_H2 (key E_h), and h for o^(h) (key F_h).
- **Group field.** group is the zero-based index of the commitment group in schedule order. At C1 it is 0 at every site. Which groups carry which objects outside C1 is fixed in Section 2.1 (own-group rule). The group is in the tag and never in the coordinate index.
- **Domain of the address.** level, object, group and j are below 2^32. Only the sites of the E1 table exist. Object 1 is read only by the window sampler and only at levels 2 to 5. Objects 2 to 7 are read only by the Z_q sampler.
- **Stream.** X_{s,j} := SHAKE256(T_OFF ‖ d_s ‖ ℓ_s ‖ LE32(j)), read from its first byte. The input is 84 bytes. H_off is SHAKE256 of FIPS 202.
- **Chunks.** Chunk j serves coordinates 4096j to 4096j + 4095 of the site, so coordinate i reads chunk j = ⌊i/4096⌋. A window chunk reads at most 4,096 bytes and a Z_q chunk at most 131,072. Unread output is discarded. The last chunk may be short. The first n offsets of a site do not depend on the requested length [run: s03].
- T_OFF := protocol_tag("akita-pcs/offset-xof/v9").
- Neither tag is prefix-comparable with any of the 17 domain names that part 1 extracts from the Akita, jolt-transcript and spongefish sources, or with the v9 renamings of the akita-pcs tags (R10), written or zero-padded [computed, part 1]. This compares names. The separation that matters is the next item.
- The leading 32 bytes of the real inputs are pairwise distinct: the derived session identifier (standalone v8 and v9, and jolt-transcript's), T_SIDE, T_OFF, LE64(6) ‖ "domain" ‖ … for the setup XOF, and the tags of the SHA3-256 field and commitment digests [computed, part 1, 10 strings; run: s09 `cost_and_prefix.log`, 12 strings including three descriptor digests]. T_SIDE and T_OFF first differ at byte 17.
- The tag does not bind q, the window, the sampler or the site length. They are bound through the schedule digest, which d absorbs (R4, R10).

**Response sampler.** Coordinate i takes byte (i mod 4096) of its chunk and maps it as follows. A response offset is a signed integer. "b mod 32" and "b mod 64" are the low 5 and 6 bits of the byte. All three windows are exactly uniform [computed, part 1].

| Level | Window | Offset from byte b |
|---|---|---|
| L2 | W_2 = [−136, 119] | b − 136 |
| L3 | W_3 = [−16, 15] | (b mod 32) − 16 |
| L4, L5 | W_4 = W_5 = [−32, 31] | (b mod 64) − 32 |

This table is normative for this schedule. Informative: both implementation arms reproduce it by a rule, the range of the low balanced digits of the response base that fit one byte (two base-16 digits at L2, one digit at L3 to L5). The arms phrase the rule differently (the low δ_f − 1 digits in s01; the low min(⌊8/log2 b⌋, δ_f) digits in s02). They agree on this schedule [exact: s01, s02], and the table decides.

**Z_q sampler.** It is defined for q = 2^32 − 99 only.
- Word t of a chunk is bytes 4t to 4t + 3, little-endian.
- Element 0 of a chunk starts at word 0. Each later element starts at the word after the last word its predecessor read.
- An element takes the first word w < q. If 8 consecutive words are all ≥ q, it takes the eighth word mod q, and the next element starts at the ninth.
- A Z_q offset is the integer in [0, q).
- The sampler is total, reads at most 8 words per element, and is within (99/2^32)^8 = 2^−202.97 of uniform per element [computed, part 1; exact: s03, total variation 2^−202.965147].
- This replaces the unbounded rejection of soundness.md 1.1. Section 5.4 explains why totality matters.

We write Off_s(π) for the offsets of site s on a transcript prefix π. By construction, Off_s(π) is a function of the absorb calls of π and of (H_side, H_off), and of nothing else.

Reference vectors for the digest chain, the streams and both samplers exist in two independent implementations that agree byte for byte, and agree with part 1 of `final_checks.py` [run: s03, 167 vector lines, Rust and Python]. They use synthetic messages and index coordinates 0 to n − 1. They do not cover the coordinate order inside a site, which Section 2.1 now fixes. The implementation of the inner offsets passes three reference-vector tests on the 17-digest chain, 25 Z_q sites (619,520 values) and 8 response-window sites of those vectors [run: s22].

### E1. Keys and derivation sites

The order within level h follows Figure 4 of the paper and the code (`fold/challenges.rs:24-38`, `fold/mod.rs:110-119, 275-282`, `transcript_grinding/replay.rs:570-600`). Figure 4 omits the proof-of-work nonce. It is added here from the code, and Remark 10.18 covers it. A logged 30-variable run shows the order FoldResponseNonce, GrindingNonce, GrindingCheck, fold Challenge, next-witness atoms at all 7 folds [run: s12].

… ṽ (L2 to L5) → **[E_h]** → v_pub^(h) → ϑ → attempt nonce → proof-of-work nonce → **[F_h]** → c_h (squeezed with nothing absorbed in between) → C_{W,h+1} → α_h, τ0, τ1 → range, norm and fused sum-checks → …

At C1 no claim-batch challenge is drawn, so ϑ is empty. This changes no key.

**Keys.**
- **E_h** is d after the last absorb call before the first absorb call of v_pub^(h). In the order above that is:
  - at L0, the last preamble or application message;
  - at L1, L0's handoff v_W;
  - at L2 to L5, ṽ.

  The positional definition is the normative one. Whether the code makes another absorb call between ṽ and v_pub was not traced [read: s20 B11]. Soundness does not depend on the answer: either position precedes v_pub^(h).
- **F_h** is d after fold h's accepted proof-of-work nonce is absorbed. It digests exactly the messages of the stage input of c_h. At C1 every fold and the terminal has a proof-of-work entry (10, 6, 4, 3, 3, 3, 3 work bits at levels 0 to 6) [run: `referee-fixes/k5_plan_dump.log`], so F_h is defined at every level. A schedule with a fold that has no work entry is outside this specification.
- **T_{h+1} := F_h.** The inner offsets of the successor commitment C_{W,h+1} are keyed at F_h, before C_{W,h+1} is absorbed. Their tags carry level h + 1 (E0).

| Level h | T_h objects (key F_{h−1}, level tag h) | E_h objects (key E_h) | o^(h) (key F_h) | Rows edited |
|---|---|---|---|---|
| L0 | none (root, R1) | u_e 262,144; u_H1 256; u_H2 128 | none | (102'), (100'), (106'), (47') for H |
| L1 | u_t 225,280; u_F1 1,024; u_F2 128 | u_e 56,320; u_H1 256; u_H2 128 | none | (102'), (100'), (104'), (105'), (106'), (47') for F and H |
| L2 | u_t 38,400; u_F1 256; u_F2 128 | u_e 3,840; u_H1 256; u_H2 128 | 131,072 in W_2 | (103''), (101'), (104''), (105'), (106'), (47') |
| L3 | u_t 12,288; u_F1 256; u_F2 128 | u_e 1,536; u_H1 256; u_H2 128 | 65,536 in W_3 | as L2 |
| L4 | u_t 7,168 | u_e 1,024 | 32,768 in W_4 | (103''), (101'), (104''), norm (81') to (93') |
| L5 | u_t 7,168 | u_e 896 | 16,384 in W_5 | as L4 |
| T | none | none | none | none. The terminal tests L5's primed rows |

That is 619,520 inner offsets and 245,760 response offsets per verification [exact: s03, s06, s20]. The inner lengths come from `soundness/cost.log`. Every rebuilt successor-witness length equals the published one.

Inner offsets start at L0 (key E_0), so they are already in w^(1). Response offsets start at L2, so the response digits in w^(1) and w^(2) are those of z and from w^(3) on those of y.

The offsets of one verification take 228 SHAKE256 calls and at least 20,169 Keccak-f permutations when squeezed on demand [exact: s09, s20].

### E2. Prover changes

At each site, the prover decomposes the shifted value, by the paper's lift rule (line 1397):
- t̂ = G^{-1}_{b_open}(A s + u_t);
- û_1 = G^{-1}_{−2}(B x + u_F1) for each slice x of t̂;
- ξ_2 = G^{-1}_{−2}(F_1 û_1 + u_F2), with p = F_2 ξ_2;
- ê = G^{-1}_{b_open}(e + u_e);
- v̂_1 = G^{-1}_{−2}(D ê + u_H1);
- ξ_2 = G^{-1}_{−2}(H_1 v̂_1 + u_H2).

At L2 to L5, the prover sets y := z + o^(h) over Z and commits the δ_f balanced digits ŷ of y in place of the digits of z. The offset is an integer added before decomposition. It is not a digit. At L2 its window spans two digits. Admission is in E6 and R8.

Not changed: the digits ẑ of z at L0 and L1, the root t̂, the quotient digits at L0 and L1, and the terminal response, which is sent in the clear.

### E3. Rows (Figure 5, lines 3300 to 3352)

The response read by every row is z := G_{b_z} ŷ − o^(h) at L2 to L5, and z := G ẑ at L0 and L1.

```
(104')   Σ_i c^A_i (G t̂_i − u^t_i) = A z                          L1; L0 keeps (104)
(104'')  Σ_i c^A_i (G t̂_i − u^t_i) = A (G_{b_z} ŷ − o^(h))          L2 to L5
(105')   B x_σ − G_{−2} û_{1,σ} = −u_{F1,σ}                         compressed C_{W,h}: L1 to L3
(106')   D ê − G_{−2} v̂_1 = −u_H1                                  compressed D: L0 to L3
(47')    K_1 ξ_1 − G_{−2} ξ_2 = −u^(2),  (K_1, u^(2)) ∈ {(F_1, u_F2), (H_1, u_H2)}
(47), last relation   K_2 ξ_2 = p, unchanged
(102')   Σ_i c_i (Ĝ ê_i − Pack(u^e_i)) = L(G ẑ)                    L0, L1
(103'')  Σ_i c_i (G ê_i − u^e_i) = aᵀ (G_{b_z} ŷ − o^(h))           L2 to L5
(100')   target v_root + Σ_{g,c,i,t,u} ω^(100)_{g,c,i,t,u} u^e_{g,c,i,t,u}   L0, L1
(101')   target v̄_root + Σ_{g,c} ϑ_{g,c} θ_g ω_{Tr,g}(u^e_{g,c})            L2 to L5
```

Earlier versions called the row K_2 ξ_2 = p "(48)". In the paper, (48) is the depth-0 row M x̂ = p, and K_L ξ̂_L = p is the last relation of (47) (lines 2232 to 2236).

u_e is read by two rows of a level: the fold-evaluation row (102')/(103'') and the scalar row (100')/(101'). Both MUST read the same vector in the same order (R3). The order is fixed in Section 2.1. Row (102') as displayed does not say which challenge or which basis Pack uses; Section 2.1 fixes both: the canonical challenge in the subring R_s evaluated at α, and one coordinate plane per element β_t of the canonical F_q-basis of F_{q^4}.

**At α, lift route (L0, L1).** In (113) to (115), replace:
- [t_i](α) by [G t̂_i](α) − u^t_i(α);
- [e_i](α) by [G ê_i](α) − u^e_i(α);
- each compression image likewise.

The offset products are unreduced, c_i(α)·u_i(α). The quotients are the paper's.

**At α, quotient-free route (L2 to L5).** The public term Y_r(α) of (120) changes by the reduced offset terms, with κ from (117):
- rows (104'') and (103''): Y_r(α) gains + Σ_i Σ_j u_{i,j} κ_{c_i,α}(j);
- rows (105'), (106') and (47'): Y_r(α) gains − Σ_j u_j α^j, that is κ_{1,α}(j) = α^j with the sign of the displayed rows.
- The response offsets enter through realization (b) below and do not enter Y_r(α).

### E4. Fused sum-check and the norm check (L2 to L5, norm at L4 and L5)

**Realization (b) in (125).** Let ū be the table on the witness cube with ū(π(u, 0)) = o_u at the plane-0 response cells, u ∈ [N_A], and 0 elsewhere. Only the relation term is shifted:

```
(125')   V' + γ s_claim = Σ_x [ (w̃(x) − ũ(x)) m_τ(x) + m_tr(x) w̃(x) + (γ eq̃(r_virt, x) + ζ_bin eq̃_Ibin(r_virt, x)) w̃(x)(w̃(x) + 1) ]
```

- V' is the paper's V_{α,τ1} with the inner-offset terms of E3. It contains no response-offset term. completeness-final.md writes V^Q for it.
- **m_τ** is `eval_flat_at_point` (rows consistency/fold-evaluation, A, B, D) plus the compression weight (`ReducedCompressionRelationWeights::evaluate_at_point`), after ring switching.
- **m_tr** is the trace weight (scalar row, ê cells only). It and the norm binding weight m_bind of (93') at L4 and L5 multiply w̃ unshifted.
- The paper's m_τ1 of (125) is m_τ + m_tr. The paper-level statement is (w̃ − ũ)·m_τ1, and that is what the proof uses (step P4). The split agrees with it on the cube exactly when Σ_x ū(x)·m_tr(x) = 0, which holds when m_tr vanishes on the plane-0 response cells, the only cells where ū is not zero. By U3 (step P4) the response enters only the fold-evaluation row (103'') and the A row (104''), so every weight that reads no response cell vanishes there.
  - **Traced in the code at 999b59f0 [read: s21, each line reopened for this revision].** The code's evaluation-trace weight reads no response cell, and the row (103'') is carried by `eval_flat_at_point`, inside m_τ.
    - The relation rows are laid out as "[consistency_g | A_g | B_g]_g | D" (`akita-types/src/proof/relation.rs:17`).
    - "Physical M rows are `consistency | A | B(u) | D(v)`; EvaluationTrace is absent from physical M", and the trace contributes one weight "on the `e_hat` digit segment" (`akita-cpu-backend/src/opaque/sumcheck/relation_range_image/mod.rs:37-42` and `45-46`, module documentation). The same lines pair the row order `consistency | A | B(u) | D(v)` with `FoldEvaluation | A | B(u) | D(v)`, so the consistency row is the fold-evaluation row (103'').
    - The consistency weight multiplies the ê term and the z term of the reduced structured evaluation (`akita-verifier/src/setup_contribution/structured_reduced.rs:254` and `257-275`); the t̂ term of line 254 carries the A-row weights. This evaluation is summed into `eval_flat_at_point` (`akita-verifier/src/relation/evaluation.rs:32-48`, through `evaluate_relation_weight` and `evaluate_structured` at `384-428`).
    - The A rows read the z segment (`akita-types/src/setup_contribution/plan/setup_index_weight.rs:409`, `z_coefficient_index` under `group.n_a != 0`).
    - The trace weight is built on the E segment only (`akita-verifier/src/relation/evaluation_trace.rs:21`, "compact E-segment geometry", and `444-466`, where its first cell is `e_coefficient_index` and its end is bounded inside the live witness).
  - So Σ_x ū(x)·m_tr(x) = 0 on the cube. The runs agree: with the trace term unshifted and real offsets, honest proofs verify in both arms, and a verifier that omits the shift on m_τ rejects [run: s01, s02].
  - At the last point r_2 the split matters, because ũ(r_2)·m_tr(r_2) is not zero in general. Two implementations that split differently do not interoperate. The split is therefore normative.
- Both implementation arms chose this split independently [run: s01, s02]. In `akita-verifier/src/stages/stage2.rs:309-342` the linear part of the last-round value is `w_eval * (relation_weight + coefficient_packing_weight) + compression_oracle + trace_oracle + physical_l2_oracle`. ũ(r_2) multiplies the relation weight and the compression weight. It does not multiply the trace term or the `physical_l2_oracle` term. γ is `batching_coeff` and multiplies only eq̃·w(w + 1).
- L0 and L1 keep (125) with V'.

**Norm check at L4 and L5.** It is written out in full in Section 6.1. The verifier:
- computes õ(r_virt) and ũ(r_2), N_A E×K multiply-accumulates each;
- subtracts õ(r_virt) at the leaf of (90');
- leaves the binding (92) and its summand P_bind in (93) unshifted.

### E5. Verifier constants, digest and version

- **R7 bound.** The per-claim bound |p̄| ≤ block_len·(b/2)² becomes block_len·B'_a·B'_{a'}, with B'_0 = 63 and B'_1 = 32. block_len stays min(no-wrap limit, 4096, N_A) = 4096. The unedited bound has two code sites, and both change [read: s20 B2; computed, part 3]:
  - the per-claim test, `akita-verifier/src/stages/physical_l2_norm.rs:182-197`;
  - block selection and shape validation, `akita-params/src/sis/physical_l2.rs:220-241` and `250-316` (`validate_integer_soundness`), which the verifier calls first, at `physical_l2_norm.rs:166-167`. With B'_0 in place of b/2 on plane 0, this site checks (87') and U'_dir. With only the first site changed, the code would check (87) and U_dir. At C1 the outcome is the same.
- **Attempt counts.** N_try,h = 4,096 for every response-producing stage, L0 and the terminal included. This is the verifier's accepted nonce width (12 bits), and the plan digest already binds it (`akita-params/src/transcript_grinding.rs:41-55`). The verifier checks only that width (`replay.rs:589-602`) [read: s12]. With the prover forced to start at nonce 5 and at nonce 200, all 7 levels kept that nonce and the unmodified verifier accepted [run: s12].
- **Schedule digest (R4, R10).** It binds the offset profile, the samplers and tags, the C1 caps and (λ_FS, Q_max) = (50, 2^64). It also binds the challenge-filter definition of E7. The paper's Chal_g already "specifies ... every filter" (line 2425) [read: s23]. N_try,h is bound today through the plan digest's nonce width (previous item), not by a new field. N = 256 is prover policy and is bound nowhere. The schedule artifact has no field for the new items, so binding them needs a format change; that format, and whether the digest also binds N = 256, are open (Section 2.1).
- **Version.** PROTOCOL_VERSION becomes 9 and every `akita-pcs/…/v8` tag becomes `…/v9`. A v8 verifier then never accepts an edited proof, and the reverse holds too. In the two implementation arms the version change required new values for four (s01) and five (s02) pinned-answer tests [run: s01, s02].

### E6. Prover: admission, previews and the restart policy

This section concerns completeness. No verifier check reads it, and no term of (F) reads it. It enters soundness only through S2 (Section 7).

**Admission.** A fold attempt at L0 to L5 is admitted when:
- (A1) its proof-of-work search finds a nonce;
- (A2) every fold-challenge sampler succeeds;
- (A3) every coordinate of the tested value lies in [−M, T] of (147). The tested value is z at L0 and L1 and y = z + o^(h) at L2 to L5;
- (A4) at L4 and L5, ‖z‖² ≤ S_max. The cap is tested on z, not on y.

The decomposition of y must not drop a final carry. (A3) implies that. A terminal attempt is admitted when (A1) and (A2) hold, every coordinate of z_T fits the scheduled encoding (i16, payload at most 24,576 bytes), and ‖z_T‖² ≤ cap_T. That is the paper's rule (line 3761).

**Previews and commit.**
- Each attempt runs on a preview that starts from a copy of the live sponge and of the live d.
- The preview absorbs the attempt nonce, then the accepted proof-of-work nonce, into both.
- o^(h) and c_h are derived on the preview at F_h.
- A rejected attempt leaves the live sponge and the live d unchanged.
- For the kept attempt, commit installs the preview's sponge and the preview's d on the live channel.
- C_{W,h+1} and its T_{h+1} offsets are computed after commit, for the kept attempt only.

**Restart policy P_256.**

```
Y_0: everything before fold 0's first attempt. It ends in the state Σ_0 = (sponge, d, argument string, plan cursor).
for n in 0 .. 255:                                   (root phase n)
    start from Σ_0
    run the fold-0 attempt with nonce n; if not admitted, next n
    for stage in L1, L2, L3, L4, L5, T:
        try nonces 0 .. 4095 on previews; keep the first admitted
        if none is admitted, next n
        commit the kept attempt
    if at any point of the phase a tensor factor is zero or a field challenge pool runs out, next n
    output the live argument string
abort
any proof-of-work search failure: abort
any field pool failure before the loop: abort
```

- The output holds the messages of Y_0 and, per stage, only the kept attempt's messages.
- An implementation need not save Σ_0. In the code the prover's private state after Y_0 cannot be copied, and spongefish 0.8.0 does not let a prover state be copied or its argument string truncated. An implementation rewinds the channel, recomputes Y_0, which is deterministic, and checks that it reaches Σ_0 [run: s04, s02]. The honest query count of Section 7 already counts Y_0 once per phase.
- N = 256 root phases is prover policy only. P_256 never emits a fold-0 nonce in [256, 4095], which the verifier would accept.
- The code at 999b59f0 has no zero test on the tensor factor, in prover or verifier [read: s04]. That restart event is specification.

### E7. Exact challenge filter (L4, L5 and T)

Added on 25 December 2026. The completeness proof needs it (completeness-final.md Section 7). The soundness consequences are in P14, P17 and P18.

- **Rule.** At L4, L5 and T a candidate c of the weight-31 ternary shell in Z[X]/(X^128 + 1) is accepted if and only if ρ(c) = max_ω |c(ω)| ≤ 13. No shell element has ρ(c) = 13, so this equals ρ(c) < 13. The pool layout, the candidate order and the run-out rule are unchanged. This replaces the fixed-point predicate of `op_norm.rs` (`accept_strict_parts`), which rejects candidates it cannot decide.
- **Unchanged.** L0 to L3 use families with no operator-norm rejection, and E7 does not touch them. 13 is Γ for this family: Table 12 of the paper (line 9522) lists d = 128, counts (31, 0), T = 13, and the catalog row uses it at L4, L5 and T.
- **The predicate is witness independent, deterministic and efficient.** It reads only the candidate. So it is a filter in the paper's sense (line 1374), and the exact family is the largest member of the sandwich (290).
- **The no-tie fact** [argued: s23]. Let b(X) = 169 − c(X)·c(X^-1) mod (X^128 + 1), an integer polynomial of degree below 128. If b(ω) = 0 at one root ω of X^128 + 1, then X^128 + 1, which is irreducible over Q and is the minimal polynomial of ω, divides b, so b = 0. But the constant coefficient of c(X)·c(X^-1) mod (X^128 + 1) is Σ c_i² = 31, so b has constant coefficient 138. Hence |c(ω)|² ≠ 169 at every root, for every element of the shell. Equivalently: equality at one root would force |c(ω)|² = 169 at all roots, but their mean is 31. So {ρ ≤ 13} = {ρ < 13} on the shell, and the exact test has no tie to break. The same holds for the d = 64 family, where Σ c_i² = 31 + 4·11 = 75 ≠ 324. A tie is possible for other families (a single coefficient m at threshold m), so this fact is stated for the two shipped families only and must not be relied on elsewhere.
- **Separation bound** [argued: s23; run on samples; not in Lean]. β = 169 − |c(ω)|² lies in the ring of integers of the maximal real subfield of Q(ζ_256), of degree 64. Its norm is a nonzero integer, the product over the 64 real embeddings of 169 − X_k with X_k = |c(ω_k)|². Since 0 ≤ X_k ≤ 31² = 961, each factor has absolute value at most 792. So |β| ≥ 792^-63 = 2^-606.7.
- **Precision.** With F fractional bits and a table error of e units in the last place, the error in |c(ω)|² is at most about 2^11.5·e·2^-F. F = 640 leaves about 21 bits for e. "640 bits" means 640 fractional bits with a certified table error, not 640 bits in total. At that precision an evaluation cannot be undecided on the two shipped families.
- **Consensus.** Prover and verifier derive challenges through one function (`draw_fold_challenges`; verifier `fold/challenges.rs:29-31` and `fold/terminal.rs:140`, prover `fold_grind.rs:106, 140`), and no verifier check re-tests the norm [read: s23]. So the change is symmetric when both sides ship the same predicate. It changes challenge derivation on band candidates, and every later candidate index in that pool shifts, so it is a consensus change and is bound by the version and the schedule digest (R10).
- **The band is two-sided** [read: s23; lean-plan slice17]. The candidates the coded predicate cannot decide include some with ρ slightly above 13, which both filters reject. The lower edge of the band depends on the phase of c(ω): 31 to 43.8 units of 2^-48 below 13.
- **Test vectors.** The exact branch would fire about once in 10^11 candidates (slice17's figure, not re-measured), so random testing does not reach it. The 47 shell elements of `lean-plan/annulus/witness.json` are test vectors: the exact filter accepts each at every shift, with 169 − ρ² ≥ 2^-38.6, and the coded filter rejects each at some shift [run: s23 `check4b.py`]. Vectors with ρ just above 13 are also needed and do not exist yet.

## 2. Normative requirements R1 to R12

- **R1.** There MUST be no offsets on:
  - the root application commitment;
  - registered setup commitments' t̂ and F digits;
  - the terminal.
- **R2.** H_side and H_off MUST be separate from H_FS. They are separated from each other and from H_FS by the first 32 input bytes (T_SIDE, T_OFF, session identifier; R11). They are never absorbed into the transcript and never programmed. The verifier MUST recompute every offset. The proof carries none, and a verifier MUST NOT read an offset or a digest from the proof.
- **R3.** Offsets MUST use canonical indexing that does not depend on chunking or batching:
  - u_e by (g, c, i, t, u) of (100);
  - u_t by the A-image order;
  - u_F and u_H by slice and row;
  - o^(h) by response coefficient u ∈ [N_A], in the order of π.

  Each successor commitment MUST be keyed once, at its creation site T_{h+1} = F_h. The two rows that read u_e at a level MUST read one vector in one order. The linear order inside an inner-offset site is the one of Section 2.1 (closed on 25 December 2026).
- **R4.** The schedule digest MUST bind the offset profile: sites, lengths, tags, windows and samplers.
- **R5.** There MUST be one vector o^(h) per fold attempt. The A row, the fold row, the norm limbs and the leaf of (90') MUST all read it.
- **R6.** Offsets MUST be derived as in E0 and E1:
  - from the side digest of absorbed messages only, with the digest unit of E0;
  - at E_h for u_e and u_H;
  - at F_h for o^(h) and T_{h+1};
  - with the capped Z_q sampler and the byte window sampler.

  No key may include a message absorbed after its site, and no offset may come from the sponge state. A copy of the transcript MUST copy d, commit MUST install the preview's d with its sponge, and an empty absorb MUST NOT change d.
- **R7.** In the norm check:
  - the binding (92) and P_bind MUST be unshifted;
  - the prover MUST send the unshifted z̃_a(r_virt);
  - the verifier MUST use z̃_0(r_virt) − õ(r_virt) at the leaf of (90') for plane 0 only;
  - B'_0 = 63, (87') MUST hold, and the per-claim bound is block_len·B'_a·B'_{a'}, at both code sites of E5;
  - the direct route is allowed only if max{U_dir', S_max} < q.

  Realization (b) MUST shift only the m_τ term of (125), with m_τ as in E4.
- **R8.** The prover MUST test the range (147) on y = z + o, test the cap S_max on z, commit the digits of y, and reject a dropped final carry. This is a completeness requirement.
- **R9.** The response-offset target MUST be realized by the shifted witness (125'). This needs U3, proved in step P4.
- **R10.** The schedule digest MUST bind:
  - the response-offset profile (levels 2 to 5, windows, samplers);
  - the C1 caps;
  - (λ_FS, Q_max) = (50, 2^64);
  - PROTOCOL_VERSION 9;
  - the challenge-filter definition of E7 at L4, L5 and T (the exact predicate ρ(c) ≤ 13, not the fixed-point predicate).

  N_try,h = 4,096 for every response-producing stage is the verifier's accepted nonce width. It is bound today through the plan digest's nonce width (E5), and R10 adds no field for it. N = 256 root phases is prover policy: no verifier check reads it, and nothing binds or records it today. The schedule artifact has no field for the offset profile or for (λ_FS, Q_max), so binding these new items needs a format change, which is open (Section 2.1) (D9).
- **R11.** The 32-byte session identifier that initializes the transcript sponge MUST differ from T_SIDE and T_OFF, and from the first 32 bytes of every other input hashed with SHA3-256 or SHAKE256 by the protocol. The standalone identifier satisfies this [computed, part 1; run: s09, s17]. A caller that runs Akita on its own channel (`proof_stream.rs:253-257`) MUST check it for its identifier, and a verifier MUST reject a session identifier equal to T_SIDE or T_OFF. Without R11 the separation of A2 fails: with the identifier set to T_OFF and 104 chosen bytes, the first squeeze of the transcript is an H_off stream [run: s09, s17].
- **R12.** The verifier and the prover MUST decide ρ(c) ≤ 13 exactly at L4, L5 and T (E7). An implementation MAY use the fixed-point test first and MUST decide the undecided band with an evaluation of at least 640 fractional bits and certified table error; that evaluation cannot be undecided, since |169 − |c(ω)|²| ≥ 792^-63 [argued: s23]. An undecided result MUST abort and MUST NOT be read as reject. Prover and verifier MUST use the same predicate. No code implements R12.

### 2.1 Specification choices: closed and open

Three choices were open in the version of 20 December and are closed here. They are fixed by the one implementation of the inner offsets (s22, `o10-formulas.txt`), at fp32 dense, 30 variables, C1; prover and verifier use the same formulas in the logged runs [run: s22]. None is used by a proof step of this document. The remaining open choices follow the closed ones. Each open choice must be fixed before test vectors for the whole edit can exist.

**CLOSED: the linear coordinate order inside an inner-offset site** (s03 O10, s20 B9).

Conventions:
- A site is (key digest, level tag, object, group). Its offsets are Off[0], ..., Off[len − 1] of the Z_q sampler of E0 in stream order (chunk j covers Off[4096j .. 4096j + 4095]).
- A coordinate is one Z_q coefficient in the power basis 1, X, X², ... of the ring the value lives in. The offset is added to that coefficient before the decomposition, never to a digit.
- Every index is row-major (last index fastest). All indices start at 0.
- For a group at level h: C claims (1 at C1), B live blocks per claim, n_A rows of A, d_A the inner ring dimension (2048 at L0 and L1, 128 at L2 to L5), k = 4 the extension degree, s = 128 the dimension of the challenge subring R_s.
- The group is in the site tag and never in the coordinate index.

Formulas:

```
u_t  (object 2, key T_h = F_{h-1}, L1 to L5)
     len = C·B·n_A·d_A
     idx(c, i, r, J) = ((c·B + i)·n_A + r)·d_A + J
     c claim, i block, r row of A, J coefficient of t_{c,i,r} in R_{d_A}

u_e  (object 5, key E_h, L0 to L5)
     trace levels L2 to L5:    len = C·B·d_A
                               idx(c, i, J) = (c·B + i)·d_A + J
     packing levels L0, L1:    len = C·B·k·s
                               idx(c, i, t, u) = ((c·B + i)·k + t)·s + u
     J coefficient of e_{c,i} in R_{d_A}; t the plane of the basis element β_t;
     u the coefficient in R_s

u_F1, u_F2, u_H1, u_H2  (objects 3, 4, 6, 7; keys T_h, T_h, E_h, E_h)
     len = R·d,  d = 128
     idx(ρ, j) = ρ·d + j
     ρ = 0 .. R − 1 runs over the ring elements of the digitized image in
     relation-row order: u_F1 the B rows of the group (slice-major, then row);
     u_F2 the rows of the first F map; u_H1 the D rows; u_H2 the rows of the
     first H map. The terminal images F_2(..), H_2(..) carry no offset.
```

Both rows that read u_e use the one index above: the consistency row ((102') at L0 and L1, (103'') at L2 to L5) and the scalar opening row ((100') at L0 and L1, (101') at L2 to L5). This is R3. The index ρ in this display is a row index, not the operator norm of E7.

C1 lengths [run: s22]: u_e 262,144 / 56,320 / 3,840 / 1,536 / 1,024 / 896 at L0 to L5; u_t 225,280 / 38,400 / 12,288 / 7,168 / 7,168 at L1 to L5; u_F1 1,024 / 256 / 256 at L1 to L3; u_F2 128; u_H1 256; u_H2 128. These agree with the lengths of E0 and E1.

What the verifier adds to the public target of the fused stage-2 sum-check. Here eq_r = eq(τ_1, r) for relation row r, α is the ring-switch point, v(α) = Σ_j α^j·v[j], and c is the fold challenge in the ambient ring R_{d_A}:

```
P(c, v) = c(α)·v(α)                        lift route, L0 and L1
P(c, v) = (c·v mod X^{d_A} + 1)(α)         quotient-free route, L2 to L5

(104') / (104'')   + Σ_r eq_r · Σ_{c,i} P(c_{c,i}, u_t[c,i,r])
(103'')            + eq_cons · Σ_{c,i} P(c_{c,i}, u_e[c,i])
(102')             + eq_cons · Σ_{c,i} c_{c,i}(α) · Σ_t β_t · Σ_u α^u · u_e[c,i,t,u]
(101')             + eq_trace · Σ_c γ_c · Σ_i L_i · Σ_J tr[J] · u_e[c,i,J]
(100')             + w_scalar · Σ_c γ_c · Σ_i L_i · Σ_t β_t · Σ_u tail_u · u_e[c,i,t,u]
(105')             − Σ_{B rows ρ} eq_ρ · u_F1[ρ](α)
(47') for F        − Σ_{rows ρ of F_1} eq_ρ · u_F2[ρ](α)
(106')             − Σ_{D rows ρ} eq_ρ · u_H1[ρ](α)
(47') for H        − Σ_{rows ρ of H_1} eq_ρ · u_H2[ρ](α)
```

γ_c are the claim coefficients, L_i the basis weights of the block part of the opening point, tr the inner trace vector, tail_u the basis weights of the tail part of the point. The signs are those of the row orientation at 999b59f0: the A, consistency and scalar rows carry the recomposed value with weight +1, the B, D and map rows with weight −1. Flipping one sign makes the prover's own final check fail [run: s22, during development].

**CLOSED: which groups carry which objects (own-group rule).** The specification was silent on this. u_t, u_F1 and u_F2 exist only for the level's own group, the one committed at fold h − 1. Its tag is its index at level h, after the preceding groups (setup prefix, precommitted groups). Preceding groups were committed before T_h existed and carry no commitment offsets. u_e has one site per group of the level, with tag the group index. u_H1 and u_H2 have one site per level, with tag 0. At C1 there is one group and every tag is 0, so no number of this document changes. The rule with more than one group is exercised by the workspace tests only, not by the 30-variable runs [run: s22].

**CLOSED: the challenge and the basis of row (102').** In (102') the challenge c_{c,i} is the canonical challenge in the subring R_s, evaluated at α. Pack uses one coordinate plane per element β_t of the canonical F_q-basis of F_{q^4} (`canonical_extension_basis`), t = 0 .. 3, and u is the coefficient index in R_s.

**Not fixed outside C1** [read: `o10-formulas.txt`]: a chunked witness (more than one chunk) was not run; a compression chain with other than two maps is rejected with an error; for fields other than q = 2^32 − 99 the patch derives no inner offsets.

The response order (u ∈ [N_A], the order of π) was already fixed and runs in all arms.

**Still open:**

- **OPEN: the byte format of the schedule-digest additions** (s20 B13, s01, s02). R4 and R10 say what is bound, not how: no field order, integer width or location is given. This now includes the filter definition of E7. One arm appended 84 bytes to the instance descriptor (the two tags, chunk size 4096, word cap 8, N = 256, λ_FS = 50, log2 Q_max = 64). The schedule artifact format has no field for an offset profile, a retry policy or (λ_FS, Q_max), so this is a format change.
- **OPEN (design choice): whether the schedule digest binds N = 256.** The paper says the digest binds each stage's nonce set and retry rule (lines 1887 to 1889). The code's plan digest binds the nonce width and the 4,096 attempts only. Binding N changes the descriptor on both sides. Not binding it needs no verifier change: an unedited verifier accepts the restart policy's proofs [run: s04]. Soundness does not depend on the choice. S2 is evaluated for the prover policy P_256 with N = 256, bound or not (Section 7).
- **To confirm against the code:** that no absorb call lies between ṽ and v_pub^(h) (E1), and that the encoding of every Akita message fixes its absorb calls (E0).

## 3. Theorem and bound

**Theorem F (knowledge soundness of the edited fp32 direct schedule at C1).**

Setting:
- sch is the fp32_dense direct schedule of the catalog row at 999b59f0.
- sch' is sch with E0 to E7 under R1 to R12, at C1. sch' is a specification. All of it except the exact filter of E7 runs in code as one piece (Section 11.3). sch' with the exact filter has never run.
- The model is A1 to A3. A2 is the paper's namespace convention. Its instantiation by one sponge function is noted in Section 0 (G4) and needs R11.
- The fold-challenge stage is the paper's (separately indexed coordinate streams, Section 0).
- Λ = 1, so Rel_batch^Akita is Rel_eval of (27). The root commitment and its relation are those of the unedited protocol (R1).
- P* is a classical random-oracle prover that makes at most Q queries to H_FS, the verifier's included. Its queries to H_setup, H_side and H_off are unbounded and not counted. Its Q_dig queries to H_dig enter only ε_dig.

Then there are:
- an extractor E that runs P* at most (Q + 2)·Tree_ck(sch) times in expectation;
- for each I ∈ I(sch), an ordinary Module-SIS algorithm B_I with the running time of (200) plus O(865,280) offset evaluations per run,

such that in the batch analogue of the knowledge experiment of Definition 3.7, with the statement x_batch of Theorem 10.46:

```
Pr[ V accepts and E returns no witness for Rel_batch^Akita(pp, x_batch) ]
    ≤ (Q + 1) ε_int(sch) + Δ_setup + Σ_{I ∈ I(sch)} Adv_I(B_I) + ε_dig(Q, Q_dig)        (F)
```

The first term may be replaced by the address sum (211). For Q ≤ Q_max = 2^64, the first term is at most 2^−50.47, which gives the declared λ_FS = 50.

The left side of (F) is the quantity that (210) bounds (lines 6289 to 6294). It is not κ(P*, E) of Definition 10.15 (line 4773), which already excludes R_bind witnesses and so carries no Σ Adv_I term.

**Scope of the statement.** One fixed schedule, one claim, no application segment, no schedule family, no offloading, no chunking. It is a theorem about the written specification, relative to the paper's proofs and A1 to A3.

| Term | The paper's (210), line 6294, with Lemma 10.47, on the published row | Edited sch' at C1 |
|---|---|---|
| (Q + 1) ε_int | ε_int(sch) from (194) | the same expression. The fold terms at L4, L5 and T are evaluated on the exact family of E7, which contains the published one, so each is at most its published value. The bracket 2^−114.4809 to 2^−114.4793 is unchanged (P17). ε_int = 2^−114.48 |
| Δ_setup | at most N_setup·q·2^−w, (36) | the same |
| Σ Adv_I | 35 instances. The weakest are at the table floor of 169.070 bits | the same 35 instances, keys and bits. The L5 radius at C1 is 2^43.979, inside its key 2^44 (P18) |
| ε_dig | (213), terminal t and e digests | (213), unchanged (P15) |
| side-digest collisions | none | 0 (Section 5.3) |
| Q | H_FS queries, Q ≤ Q_H + Q_ver | the same. H_side and H_off are auxiliary. In the permutation model their evaluations count in N of the instantiation note only |

The two bounds are the same expression. Every value is the same, except that the fold terms of ε_int at L4, L5 and T can only be smaller under E7; the bracket for ε_int is the same. At a fixed Q_max the edit costs 0 bits.

On the security level: 169.07 is the floor of the code's tables, 0.265·638, a lower bound and not a computed minimum. The paper states a 128-bit per-instance floor (line 9163) [read: s14; computed, part 6].

## 4. Proof

The proof replays the one-claim branch of the proof of Theorem 10.46 (lines 6326 to 6329) for sch': Proposition 10.44 in the primed form P12, Theorem 10.17 (P13), and the setup and Module-SIS steps of Theorem 10.45 (P14, P16). Theorem 10.46 itself is stated for Akita schedules and is not applied as a black box. The replay needs:
- the checkpoint structure of Proposition 10.44 and Theorem 10.17 for the auxiliary environment aux' = (z, O'), where O' = (H_dig, H_side, H_off);
- extraction-admissibility, items (i) to (iii) of Definition 9.2;
- S1 and S3 for the declared profile.

S2 is not used by the proof. Definition 9.2 says "the extractors of Section 10 use items (i)–(iii)" (lines 4021 to 4022). Theorem 10.46 reads item (iv) only in its budget step (line 6330), which uses S3, and in its closing sentence, which uses S1.

Steps labelled [quoted] use a paper result as stated. Steps labelled [proved here relative to …] redo the part of the paper's proof that the edit touches and quote the rest.

**P1. [proved here] Lemma G1.1: offsets are a total deterministic function of the absorbed messages.**

For every pair (H_side, H_off), every site s and every prefix π, Off_s(π) is defined. It is computed in O(n_s) hash-block evaluations, n_s being the site length, and depends on π only through its absorb calls.
- d is a left fold of SHA3-256 over the absorb calls with non-empty input, in order, with injective length framing, and starts at the start of the transcript (E0, digest unit).
- Squeezes do not enter it.
- The verifier's absorb calls on a prefix are fixed by the schedule and the prefix's messages: the verifier is deterministic and absorbs each message it reads in the encoding the schedule fixes. Under A1 a stage input is a message key, that is, a list of messages. So two transcripts with the same stage input have the same d at every key inside it. This is what "siblings share F_h" means in P7.
- In the instantiation the sponge does not see call boundaries or empty absorbs, and d does [run: s03, s17]. That a sponge address determines the list of messages is the injectivity of the transcript encoding (`jolt-transcript/src/setup.rs:21-24`). It belongs to A1 for the real sponge. It was not verified for every Akita message [read: s17 I3] and is listed in Section 11.
- The window sampler reads one byte per coordinate.
- The Z_q sampler reads at most 8 words per element and always returns an element of Z_q.

The checks are in `final_checks.log` part 1: exact windows, the all-rejecting input, prefix-consistent canonical indexing, length framing, the digest unit (empty absorb, absorbed form, call boundaries, preview and commit), and two runs of one fold node under different oracle tables, which get different challenges and the same offsets. Independent implementations agree [run: s03].

**P2. [assumed: A2; proved here] Lemma G1.2: aux' is independent of the challenge table J.**

Under A2, H_side and H_off are drawn independently of H_FS, of H_setup and of H_dig. The setup z and H_dig are independent of J by A1.

This is the convention the paper uses for H_setup ("domain separation makes independent", lines 1957 to 1959) and for H_dig (line 3795, Lemma 10.47). What separates the inputs:
- H_side and H_off inputs start with T_SIDE and T_OFF, and every input of the transcript sponge starts with the session identifier, which differs from both (R11) [computed, part 1].
- SHA3-256 and SHAKE256 differ in their suffix bits, so they share no input.
- The transcript sponge is the same sponge function without padding, so the first item is the whole separation from H_FS. Padding separates nothing there, because pad bytes are ordinary absorbable bytes [run: s09, s17].
- H_setup inputs start with LE64(6) ‖ "domain", and the H_dig inputs with the tag `akita-pcs/field-digest`. Both differ from T_SIDE and T_OFF in their first 32 bytes [computed, part 1].

No soundness step uses any distribution of H_side or H_off (P13). The reduction of this independence to one assumption on Keccak-f[1600] is the instantiation note of Section 0.

**P3. [proved here] Lemma G1.3: keying.**

- **(a)** Every offset that a row of level h reads is keyed at E_h, at F_{h−1} = T_h, or at F_h. Each is a prefix of the stage input of the fold challenge c_h.
  - E_h precedes v_pub^(h), which precedes the nonces.
  - F_h ends with the proof-of-work nonce, after which c_h is squeezed with nothing absorbed in between. Remark 10.18 puts the work bits and the challenge on one answer.
- **(b)** The offsets of a successor commitment C_{W,h+1} are keyed at F_h, which ends before C_{W,h+1} is absorbed. Every stage input that contains C_{W,h+1} therefore contains F_h.
- **(c)** The maps of the checkpoint structure read offsets only at keys inside their input:

| Map (Definition 10.16) | Its input | Offsets read | Keys | Inside the input |
|---|---|---|---|---|
| Comb at c_h (Corollary 10.32') | certificates sharing the stage input of c_h | T_h, E_h, o^(h) in the children's branch relations | F_{h−1}, E_h, F_h | yes, by (a) |
| Cand_ℓ, Good_ℓ at α_h | certificate through C_{W,h+1} and its successor source | level-h branch relation (T_h, E_h, o^(h)). The source decommits C_{W,h+1} under T_{h+1} | ≤ F_h | yes, by (a) and (b) |
| Coll_ℓ at α_h (Corollary 10.25') | two certificates with the same input at α_h | T_{h+1} | F_h | yes, by (b) |
| D, Bad_t on the segment from α_h to c_{h+1} (Lemma 10.42') | stage inputs of the segment | the tables of the pending claims at level h (T_h, E_h, o^(h)). At the end, the scalar row with partials computed from σ, which reads no E_{h+1} offset (Lemma 10.42(ii)) | ≤ F_h | yes |
| Comb at the terminal, Wit at the root | terminal and root prefixes | none (R1) | none | not applicable |

Every offset is keyed before the challenge of the stage that uses it. Siblings, which share the stage input of c_h, compute the same Off values. The order is the paper's Figure 4. The code matches it (soundness-fprime.md 1.4; referee item 1) [quoted: Figure 4; code read].

**P4. [proved here] Row algebra, and U3.**

*Honest prover.*
- G t̂_i − u^t_i ≡ t_i coefficient-wise, so [G t̂_i](X) − u^t_i(X) = t_i(X) as polynomials of degree below d. The same holds for e, F and H.
- The lifted products, and hence the honest quotients at L0 and L1, are those of the unedited protocol.
- G_{b_z} ŷ − o = z exactly over Z.

*Any prover.*
- On the lift route, the lifted residual of a primed row is the paper's residual minus Σ_i c_i(X) u_i(X). That sum has degree at most 2d − 2 (W2), so the residual has degree below 2d_max. Lemma 7.1 [quoted, with the offsets read as public columns of the witness, fixed before α by P3] gives k_ring = 2d_max.
  - Lemma 7.1 takes targets of degree below d_b (lines 3390, 3442 to 3448). The unreduced offset target c_i(α)·u_i(α) is not one. So the lemma is applied to w' = (w, u) and M' = [M | −c]. Its proof in Appendix D.2 (lines 8703 to 8713) uses only that everything is fixed before α [read: s08 I6].
- On the quotient-free route, the offset terms are reduced constants fixed before α (P3). Theorem 7.4 [quoted; its hypothesis is "Fix the outgoing witness, every address map, every public multiplier and right-hand side, and the canonical row order before sampling α", lines 3551 to 3552] gives k_ring = d.

*U3.* In Figure 5, the response z_g appears only in family 1, (102)/(103), and family 2, (104) (lines 3311 to 3334). Families 3 to 6 read x_B (t̂ slices), ê, the compression digits and the scalar row (lines 3336 to 3352). So M(α)(w − ū) = y(α) on the cube is exactly (103'') and (104''). The range and binary terms read the committed digits, which is intended, because they certify the digits of y.

The proof uses the paper-level form (w̃ − ũ)·m_τ1. The split of E4 into m_τ and m_tr gives the same sum on the cube when Σ_x ū(x)·m_tr(x) = 0, which E4 traces in the code [read]. The sum-check then runs on the polynomial of (125') as written, with the paper's degree and round count.

*Degree.* (w̃ − ũ)·m_τ and w̃·m_tr are multilinear times multilinear, so the summand degree 3 of (125) is unchanged.

The row equivalences are machine-checked for arbitrary matrices over any commutative ring [Lean: `row_inner_iff`, `row_eval`, `row_chain`, `row_scalar`, `plane0_recompose`, `relation_shift`; Section 11.2].

The toy checks are `soundness/algebra_check.py` (17 checks) and `soundness-fprime/rows_check.py` (23 checks), both rerun with exit 0. rows_check's log is byte-identical to the stored one. algebra_check has no stored log.

**P5. [proved here] Lemma 4.3': the compression chain under equal offsets.**

Take two openings ξ, ξ' of the same p under the same (u^(1), u^(2)).
1. By the last relation of (47), K_2 ξ_2 = K_2 ξ'_2. Either ξ_2 ≠ ξ'_2, which is a K_2 collision of the published norm, or ξ_2 = ξ'_2.
2. In the second case, (47') gives K_1 ξ_1 = G_{−2} ξ_2 − u^(2) = K_1 ξ'_1. Either that is a K_1 collision, or ξ_1 = ξ'_1.
3. In that case (105') or (106') gives M x̂ = G_{−2} ξ_1 − u^(1) = M x̂'. Either x̂ ≠ x̂', which is a collision for B or D of norm at most the certified alphabet diameter η_in (Lemma 4.3, case 1, lines 2259 to 2268), or x̂ = x̂'.

The differences are digit differences in the published alphabets, so the instances are the published ones: the K_j instances of norm 1 and the B and D instances of Section 9. Under unequal offsets, the chain ends at the inhomogeneous target u' − u. That is why P8 needs equal offsets [computed, part 5].

**P6. [proved here relative to Lemma 10.23, quoted] Definitions 10.21' and 10.22', Lemma 10.23'.**

Replace t by t* := G t̂ − u_t and e by e* := G ê − u_e in Definitions 10.21 and 10.22. The proof of Lemma 10.23 (lines 5174 to 5210) builds z_A = ι(c̄')ι(c̄)s − ι(c̄)ι(c̄')s' and uses only that both weak openings decommit the same image. With a common t*, that holds, and the norm bounds (176) and (177) are unchanged.

The node profile becomes φ^off = (shape, public data, offsets), and Corollary 10.25' holds whenever φ^off agrees. The referee's planted-kernel check (`referee_checks.log` part 3) exercises the collision branch across attempts with different response offsets.

**P7. [proved here relative to Theorem 10.31 and Corollary 10.32, quoted] Sibling extraction.**

Definition 10.30(i) fixes one prefix that ends immediately before the fold challenge. So all children of a fold-h node share F_h, and by P1 and P3 they share o^(h), T_h, E_h and T_{h+1}.

The subtraction (lines 5476 to 5514) gives:
- c̄(G t̂_q − u^t_q) = A(G ŷ^1 − o) − A(G ŷ^0 − o) = A G(ŷ^1 − ŷ^0);
- the matching fold-evaluation identity.

So s := c̄^{−1} G(ŷ^1 − ŷ^0) satisfies A s = t*_q and aᵀ s = e*_q. The response difference has no offset. Hence:
- β̄_∞ = Δ_f^cert;
- ‖ι(c̄)s‖_2 ≤ 2√S_max;
- the ℓ∞ radii 4ωΔ_f are unchanged: 53,477,172; 507,780; 507,780; 126,852 (`soundness-fprime/sis_fprime.log`, match True).

The cancellation and the bound are machine-checked [Lean: `sibling_difference`, `sibling_norm`]. The toy checks are `siblings` and `extraction` in rows_check.

The accepted set of a single response does grow by the window: at L2, z ∈ [−2303, 2047] against the published [−2184, 1911]. No step reads a single-response ℓ∞ bound. Definition 10.30, Theorem 10.31 (β̄_∞ = Δ^cert for the difference, line 5466) and Corollary 10.26 read differences [read: s17, which checked these three results only]. In a toy with a range-only level, the edited verifier accepts 84 of 4,096 attempts whose z the published verifier rejects, and over 600 prefixes with 27 reprogrammed challenges the largest accepted sibling difference is 4,094 ≤ 4,095 [run: s17].

**P8. [proved here] Corollary 10.25': every comparison uses equal offsets.**

The extractor of Theorem 10.17 combines transcripts only through Comb_r, whose inputs share a stage input (Definition 10.16(iv)), and Coll_ℓ, whose inputs have equal ξ_ℓ (item (vi)). The extractor enforces both (lines 8862 to 8888).

Inside these maps, sources are compared in three ways:
- for one commitment of the shared input: an incoming C_{W,h} at Comb, through Lemma 10.23 and the tensor-prefix leaves of Lemma 10.28; or C_{W,h+1} at Coll;
- for root commitments across occurrences (Theorem 10.45);
- against the setup reference (Lemma 10.39).

In the first case, the commitment's offsets are keyed before its absorb (P3(b)), so the shared input contains their key and both sides read the same Off value. Root commitments carry no offsets (R1), and the direct schedule has no setup reference.

The referee independently rebuilt the list of comparison sites from the paper: lines 5359, 5369, 5431, 5458, 5472, 5513, 5903, 5919, 5946, 6134, 6166, 6173, 6250, 3900 and 8732, plus the chunked sites 6905 and 6936, which are absent here. Each of them falls under one of these cases (referee item 2).

**P9. [proved here] The shifted norm check certifies ‖G ŷ − o‖² exactly.**

See Proposition G3 in Section 6.2. This also gives compatibility condition C1 of Definition 9.2 (line 3965): "a Euclidean certificate bounds the complete reconstructed response used by that equation."

**P10. [proved here relative to Lemma 10.42, quoted] Lemma 10.42': segment soundness with the paper's bad sets.**

D and Bad_t are built as in the proof (lines 6010 to 6075). Every table in a pending claim is computed from σ, the prefix and aux' (Remark 10.43), because the offsets read are Off values at keys inside the input (P3(c)). Each kind of stage is handled as follows:
- **Ring reduction.** P4: k_ring − 1 exceptional values.
- **Multilinear batches and scalar batches.** The row count, the claim count and the degrees are unchanged.
- **Sum-check rounds.** The final checks of (90') and (125') are evaluations of public multilinear functions (õ, ũ) and of the prover's evaluations.
  - If some v_a ≠ z̃_a(r_virt), the false evaluation becomes the pending claim tested by (92) and (93), exactly as in the paper.
  - If every v_a is true, the leaf is the true P'_norm(r_virt), by multilinearity.
- **Binariness.** The set I_bin and the residual are unchanged.
- **Integer norms.** By Proposition G3, if every claim p' is true, the reconstruction equals E'_int(ŷ) = Σ_u (G ŷ − o)_u², so a false norm obligation forces a false claim. The bad set is empty, as in the paper.
- **Level boundary.** Unchanged. The pending claim at the input of c_{h+1} is the scalar row with partials computed from σ.

Every bad set has the size the paper gives it, so the numbers N^st_t are those of the published row.

**P11. [quoted: Proposition 10.29; hypotheses checked] Terminal.**

T carries no offsets (R1). The subtraction s*_i = (Δc_i)^{−1}(z^(i,1) − z^(i,0)) with A_term s*_i = t_i uses only clear values. The collision bound (182) uses the published T cap. L5's primed rows on w^(6) are tested at L5's α by P10. soundness-fprime.md 5.1 checked the proof step by step.

**P12. [proved here relative to Proposition 10.44, quoted] Checkpoint structure of sch'.**

The data of Definition 10.16 are the paper's data with these substitutions:
- **Certificates.** Unchanged in form. They contain the keys of P3.
- **Comb.** Corollary 10.32' (P7), or the terminal subtraction (P11).
- **Cand_ℓ, Good_ℓ.** The successor source and its exact branch relation with the primed rows.
- **Coll_ℓ.** Corollary 10.25' (P8).
- **D, Bad.** Lemma 10.42' (P10).
- **Wit.** Src(ω).

Item by item:
- (iv) holds by P7.
- (v) and (vi) hold by P8, because "two certificates with the same input at α contain the same successor payload" (line 6172), read with the same T_{h+1} offsets.
- (vii) holds by P10.
- (viii) holds because root offsets are absent.

Every map is deterministic, polynomial time and total for every aux' (P1). The stage errors and the tree size Tree0_ck(sch) are those of the published row.

**P13. [quoted: Theorem 10.17; hypotheses checked] Checkpoint extraction holds with Good = every aux'.**

This is Proposition G1.4 in Section 5.2. It gives (160) with Pr[aux' ∉ Good] = 0.

**P14. [proved here relative to Theorems 10.45 and 10.46, quoted] Root and Fiat-Shamir.**

Λ = 1, so the proof of Theorem 10.46 takes its one-claim branch (lines 6326 to 6329): Proposition 10.44 plus the setup, extraction and Module-SIS steps of Theorem 10.45, which involve no offset (R1). Theorem 10.46 is stated for admissible Akita schedules (line 6284), and sch' has a different verifier, so this is a replay of that branch with the primed lemmas and not a quotation. Extraction-admissibility of sch', with the conditions of Definition 9.2 (not the sections E1 to E7 of this document, and not the configuration C1):

| Condition of Definition 9.2 (lines 3942 to 4022) | sch' |
|---|---|
| Family F1 to F3 (line 4014) | unchanged. The edit changes no method, route, compression path or ring-check tag, so membership is the published schedule's |
| I1 to I3 | unchanged. The root has no offsets, the source shapes are unchanged, and the final edge is TerminalInnerState |
| Condition C1: local relations, Euclidean certificate | P9 |
| Conditions C2 dimensions, alphabets, challenges; C3 shapes | unchanged (rebuilt witness lengths are equal) |
| Condition C4 certified digits | offset digits use the published alphabets. The response digits are those of y in A_{b⋆} |
| Conditions C5, C6 | vacuous: no offloaded edge, no setup group |
| Conditions E1 challenge families, E2 fold-challenge samplers, E3 tree size | L0 to L3: unchanged against the published protocol. Offsets are not challenges. L4, L5 and T: the family is the exact family of E7, and E1 is re-checked in the note below. E2: see the note on E2 below. E3: unchanged, since the tree size reads no filter |

S1 holds by P18, and S3 by P19.

**Note on condition E1 for the exact family** [argued: s23, from the paper's Theorem H.2 and lines 1364 to 1368, 9571]. E1 asks for a challenge family of at least 2^128 elements whose pairwise differences are invertible. Cardinality: the published family {ρ < τ_T} is a subset of the exact family {ρ ≤ 13}, and Theorem H.2 gives the published family at least 2^128.563 elements, so the exact family has at least as many. Invertibility of differences is a property of the shell (lines 1364 to 1368, 9571) and holds for every subset of it. Membership is decided by a deterministic, witness-independent predicate (E7). So E1 holds for the exact family.

**Note on condition E2** [read: s08 I4]. E2 and the indexed fold stage of Proposition 10.44 are the paper's model: separately indexed coordinate streams. The code at 999b59f0 squeezes one message per group and, at L4, L5 and T, takes the first accepted candidates of one pool. Neither the published protocol nor the edit meets E2 as written against that code. Theorem F is stated in the paper's model. In the code's form the fold stage is one address of weight ε_cw,h. Then (210) is unchanged, and ϵ_max in (211) is unchanged at this schedule: the largest fold weight is 1024/2^128 = 2^−118.0 at L0, below the ring-reduction weight 4095/|E| = 2^−116.00 [exact: s08; computed, part 4]. This reading is argued. The conditional-sampling condition of Lemma 10.14(ii) was not proved for the pooled message.

**P15. [quoted: Lemma 10.47; hypotheses checked] Terminal digests.**

The t and e last-block digests and their positions are unchanged: the t digest precedes the predecessor's ring-reduction and sum-check challenges, and the e digest precedes the terminal nonce.

Lemma 10.47 needs that the verifier of Π_H "accepts exactly when these checks pass and the verifier of Π accepts the expanded proof" (lines 6352 to 6354). The two verifiers absorb different byte strings: 32-byte digests in Π_H, full blocks in Π. So equal offsets are not automatic. They hold for this reason:
- Every offset key (E_h and F_h for h ≤ 5) is at or before F_5.
- The first digest position, δ_t, is absorbed in step 3 of L5, after c_5 and therefore after F_5 (lines 3796, 6411). δ_e is later.
- T has no offsets (R1).

So the absorbed prefix through every offset key is the same in Π and Π_H, the two verifiers compute the same offsets, and Π_H accepts exactly when its digest checks pass and Π accepts the expanded proof. The side digest after F_5 differs between the two and is never read. Lemma 10.47 applies, and ε_dig of (213) is added unchanged and is not multiplied by Q + 1.

The lemma also needs H_dig independent of H_FS, of H_setup and of the other oracles (line 6348). A2 gives that for H_side and H_off. Their inputs differ from those of H_dig (tag FIELD_DIGEST_TAG) in the first 32 bytes [computed, part 1].

**P16. [proved here] Lemma 10.20 with aux'.**

Lemma 10.20 (line 5015) lets B sample (z, O) independently of the embedded matrix, and needs (z, O) independent of the setup S (line 5017). A2 gives that for H_side and H_off. B_I samples H_side and H_off lazily, which simulates them perfectly, at a cost of 865,280 offset evaluations per run. If A2 is read as "fixed concrete functions", B_I simply evaluates them.

**P17. [proved here; computed] ε_int(sch') ≤ ε_int(sch), with the same bracket.**

Revision of 25 December 2026: the title read "ε_int(sch') = ε_int(sch)". With E7 the accepted family at L4, L5 and T grows, so three fold terms can only shrink. Everything else is equal.

Every term of (188) to (194) is unchanged, with one exception:
- |C^acc| at L0 to L3 is unchanged (offsets are not challenges). At L4, L5 and T it is the size of the exact family {ρ(c) ≤ 13}, which contains the published family, so W/|C^acc| is at most its published value;
- k_ring (P4);
- ⌈log n_h⌉ (same rows);
- µ'_h (same witness lengths);
- β_h (same I_bin);
- the range-tree shapes (same alphabets);
- N^norm_h = N_pair + δ_f (block_len stays 4096; Section 6.3);
- the degree-3 relation (P4);
- ε_tensor, ε_grp, ε_term and ε_batch (same receivers and claims);
- o_h = 0 (no offloading).

Term by term, ε_int(sch) = 2^−114.48: between 2^−114.4809 and 2^−114.4793, and the ends differ only in |C^acc| at L4, L5 and T [computed, part 4; run: s07].

| Input | How it was obtained |
|---|---|
| \|C^acc\| | the sampled families: 2^128 at L0 and 2^129 at L1 to L3 (the first 2^K elements of shells of size 2^128.088 and 2^129.621); certified ≥ 2^128 and at most the shell at L4, L5 and T. Both ends hold for the exact family of E7, which lies between the published family and the shell |
| W_h, k_ring, µ' | blocks, (186) and witness lengths. µ' = 26, 22, 20, 18, 17, 17 |
| N^norm | from the code's block_len: 0 at L0 to L3, 24 + 2 at L4, 12 + 2 at L5 |
| ⌈log n_h⌉ = 4, 4, 5, 5, 4, 4; β = 1 at L0 to L3, 0 at L4 and L5; ε_tensor numerators 42, 38, 34, 32 and 32 at the terminal; ε_grp = 0; ε_batch = 0 | the code's challenge ledger over 519 plan runs, 64 of 64 parameters checked [run: s07] |

- The field numerators of (189) are 4,362, 4,389, 396, 408, 456 and 444 at L0 to L5. With the tensor terms they sum to 10,633 over |E|. Part 4 recomputes the six level numerators from µ', the range-tree shapes and N^norm, and takes only ⌈log n_h⌉, β_h and the tensor numerators from s07.
- The fold terms W/|C^acc| are 1024/2^128, 110/2^129, 30/2^129, 12/2^129 and at most 8/2^128, 7/2^128 and 5/2^128.
- The k_ring terms at L0 and L1 are 8192/|E|, which is 69.70% of ε_int [exact: s07].
- An earlier version used the whole shell sizes 2^128.088 and 2^129.621 where (188) asks for the sampled family. That understated the fold terms by 0.0108 bits [exact: s07].
- **The edit changes no term other than the three fold terms of E7.** The same script on the C1 plan gives output identical to the published plan's except the title line [run: s07]. The C1 rows differ from the published rows in one field, the L5 cap, and no term of (183) or (188) to (194) reads a cap. The script brackets |C^acc| at L4, L5 and T between 2^128 and the shell, and the exact family lies in that bracket, so its output stands for E7 as well. This rests on the edited specification as written. No challenge ledger exists for the edited verifier with the exact filter, because that filter is not implemented.

`final_checks.py` also keeps a generous bracket that takes nothing from the ledger: ε_int ∈ [2^−114.538, 2^−114.297], with caps ⌈log n_h⌉ ≤ 32, β ≤ 1, a b⋆ = 128 tree shape, ε_tensor numerator ≤ 111 and ε_grp numerator ≤ 15 per receiver at the upper end. The term-by-term value lies inside it, and the bracket is common to both protocols.

**P18. [computed; planner bits quoted] I(sch') = I(sch) at C1.**

See Section 9. The ℓ∞ instances read only Δ_f (P7). The three ℓ2 instances read S_max, and their C1 radii are 2^42.932, 2^43.979 and 2^43.481, inside the keys 2^43, 2^44 and 2^44. The radii 64·13²·S_max use the challenge family only through ρ(c) ≤ 13 (Corollaries 10.26 and 10.35(ii)). Under E7 this holds by the definition of the filter. The paper's Theorem H.1 about the fixed-point predicate is no longer the source of it.

**P19. [computed] S2 and S3 for the declared profile.**

See Section 7.
- S3: (2^64 + 1)·ε_int = 2^−50.479 with the term-by-term ε_int, and at most 2^−50.30 at the upper end of the generous bracket. Both are below 2^−50.
- S2: the honest worst case under P_256 is 2^41.614 with E_plan = 1,715 (A4) and 2^42.022 with the code-only bound E_plan < 2^32. Both are below 2^64, with 21.98 bits of margin over the code-only count.

The per-search bound of 2^19 hashes is derived from code constants. The least b with |E|·2^b ≥ 4095·2^128 is 12, and the nonce range is 2^(b+7) (`akita-transcript/src/grinding.rs:1-12`) [computed, part 4]. The largest target in C1's plan is g = 12 [run: s12].

**Assembly.** The one-claim branch of the proof of Theorem 10.46, replayed with P12 to P14 and P16 to P18, gives (210) for sch' with the Δ_setup and I(sch) of the published row and an ε_int that is at most the published row's and lies in the same bracket (P17). Lemma 10.47 with P15 adds ε_dig. No step adds a term for H_side or H_off (Section 5.3). This proves (F). □

## 5. G1: the offset oracle

### 5.1 The realization chosen, and the ones rejected

**Chosen.** H_off is a separate oracle in aux, keyed by a side digest of the absorbed messages (E0). A variant that keys H_off by the full absorbed prefix and needs no digest is noted in Section 13 as an option.

**Rejected: clone-squeeze (`sponge_fingerprint`, `proof_stream.rs:912`).**
- It makes offsets answers of H_FS at a new address of the fold key.
- A checkpoint retry would then redraw them: step 3 of the extractor "replaces every entry whose key extends i" (line 8875).
- Definition 10.16(i) would need a coordinate that is never branched and has weight zero.
- That extension is not proved, so the realization is excluded (R6).
- An untagged fork at F_h is broken and not only unproved: it returns the proof-of-work check bytes and c_h themselves [read: s09, `duplex_sponge.rs:258-283`].

**Rejected: zero-weight coordinates of an indexed stage.** This needs the same extension of Definition 10.16(i) and of Lemma 10.2. It is not proved, so it is not used.

### 5.2 Proposition G1.4 [proved here]: Theorem 10.17 for stages that read offsets from aux'

**Statement.** Let aux' = (z, O') with O' = (H_dig, H_side, H_off). For every value of aux', items (iv) to (viii) of Definition 10.16 hold for the structure of P12. Every map of that structure is deterministic, polynomial time and total. Hence Theorem 10.17 applies with Good equal to the set of all environments, and (160) holds with Pr[aux' ∉ Good] = 0.

**Proof.**
1. **Allowed reads.**
   - The aux clause (lines 4759 to 4767) lets "the prover, the verifier, the relations, and the maps of Definition 10.16 … read z and query O".
   - The offsets are O' evaluated at inputs computed from the certificate's own messages (P1). Each map is one of the paper's maps composed with Off, so it is deterministic and polynomial time.
   - It is total for every aux' because the sampler is capped. That totality is what the proof needs: "its maps are defined for every aux, and only their guarantees use Good" (line 8852).
2. **Fixed environment.** The proof of Theorem 10.17 begins: "Fix aux and the random tape of P*. The extractor uses aux only through the maps of the structure and the reruns of P*, and never reprograms O, so aux is constant throughout" (line 8844).
   - The extractor reprograms only J: one entry (i, u) at an indexed stage, and the subtree Sub(i) at a checkpoint retry (lines 8862 to 8878).
   - Off does not read J (P1). So for a fixed message prefix, every rerun computes the same offsets, and a rerun that produces new messages computes the offsets of its own messages.
3. **Facts (F1) and (F2)** (lines 4725 to 4733). T_J(k) reads only J. Two tables that differ at one address make the same queries until the first query to it, because the O' answers are the same in both runs (aux' is fixed). The induction over queries is unchanged.
4. **Items (iv) to (viii) for a fixed aux'.** These are P7, P8, P10, P11 and P12. By P3, each map with input ξ reads offsets only at keys inside ξ.
   - Comb inputs share the stage input of c_h, which contains F_h.
   - Coll inputs share the input at α_h, which contains C_{W,h+1} and hence F_h.
   - D and Bad on a segment read offsets at keys at or before F_h. In particular, item (vii)(b) ("false claims remain false unless the answer lies in the bad set", text after (159)) conditions on a stage input that already fixes every offset of the pending claims.
5. **Claim 1 of the proof** (a certificate that fails its test has an answer in a bad set on its path). It conditions on all entries of K except K(k), which fixes T_J(k). The offsets are fixed by the messages of T_J(k) and by aux', so the conditioning is unchanged.
6. **Sampling games.** The indexed and nested games of Lemma 10.14 (Appendix E.1) concern the law of H_FS answers. These are unchanged:
   - (283), P_{0,r} ≤ E[N_r] ≤ Q + 1, counts H_FS queries only;
   - Remark 10.18 (work bits and challenge in one answer) is unchanged;
   - O' queries are not counted in Q, as for H_setup (line 1959) and H_dig (lines 6345 to 6348).

So (284) holds for every fixed aux', and averaging gives (160) with the first term 0. □

### 5.3 Where a digest collision enters, compared with Lemma 10.47

**Soundness: nowhere.**
- A collision of H_side, or of the inputs to H_off, makes two different prefixes read the same offsets.
- No item of Definition 10.16 requires different prefixes to have different offsets, or offsets to be uniform. Each item compares objects under one prefix (P3, P8).
- Proposition G1.4 holds for every aux', including environments in which collisions exist and are known to P*.
- The digest is never absorbed and never replaces a message in an H_FS key. The transcript absorbs the full messages as in the unedited protocol, so no expansion step is needed.
- **The term added to (F) is 0.**

**Lemma 10.47 (lines 6359 to 6415) is different.**
- There the terminal blocks are replaced by their digests inside the transcript. The H_FS key contains the digest, not the block.
- Simulating Π from Π_H needs the expansion from a digest to its block to be injective and fixed when queried. The two bad events cost ε_hash of (212), whose terminal case is ε_dig(Q, Q_dig) = (C(Q_dig, 2) + 2Q·Q_dig)/2^256 (213).
- That term remains in (F), unchanged, because the code at 999b59f0 uses last-block digests for t and e (`t_field_elems 4096`, `e_field_elems 512`).

**Completeness side only.**
- Fresh offsets per attempt need distinct H_off inputs. A collision among the honest prover's N_d side-digest values costs at most N_d²/2^257. N_d counts the H_side evaluations of the honest prover.
  - With a digest step on every proof-of-work search copy (allowed by E0), N_d ≤ 2^42.022, the code-only count of Section 7.1, and the term is at most 2^−172.956.
  - An implementation that skips the digest on search copies has N_d ≤ 50,721,536 < 2^25.6, and the term is at most 2^−205.807.
- Either way the term enters the completeness bound of completeness-final.md, Theorem 8.1, and not soundness. At C1 that bound is ε(0) ≤ 2^−162.050187 with the larger count and ε(0) ≤ 2^−162.050939 with the smaller. Both are below 2^−162.05 [exact: s05 `pow_digest.log`; the certified table of s19; computed, part 4, for the two collision terms].

### 5.4 Counterfactuals

| Variant | Effect |
|---|---|
| The key includes a message absorbed after its site, such as C_{W,h+1} | siblings read different o^(h) (`final_checks.log` part 1). The certified difference envelope becomes Δ_f + \|W\| − 1, and the ℓ∞ radii become 539,400 at L2 and 130,696 at L3, outside I(sch). Excluded by R6 |
| Offsets from the sponge state (clone-squeeze) | offsets become J entries that a checkpoint retry redraws (5.1). Excluded by R6 |
| Unbounded rejection sampler | Off is not total or polynomial time for every function H_off, so the maps of P12 are not defined for every aux, which line 8851 requires. Excluded by the cap |
| The digest includes challenge values | not a break, since the challenges in a prefix are part of its stage input. Excluded because it adds nothing and would make Off depend on J |

## 6. G3: the shifted exact Euclidean norm check

### 6.1 Equations

These apply at L4 and L5. Both are on the digit-expanded route with δ_f = 2, b = b_z = b⋆ = 64, N_A = 32,768 (L4) and 16,384 (L5). The committed limbs are the digit planes of ŷ, the digits of y = z + o, stored unshifted. The offset is subtracted in three places, all on plane 0 only: z_u^Z, the claim tables, and the leaf of (90').

```
(81')  z_u^Z := Σ_{a<δ_f} b^a w^(h+1)(π(u,a)) − o_u,  u ∈ [N_A]
(82')  E'_int(ŷ) := Σ_u (z_u^Z)²;  z_u^Z mod q is coordinate u of z = G_{b,m_A} ŷ − o, the vector read by (103''), (104'')
(83')  E'_int(ŷ) = E_resp ≤ S_max  (C1 caps; canonical fixed-width encoding as in the paper)
(84')  U'_dir := N_A (B'_0 + Σ_{a≥1} b^a B_dig,a)² = N_A · 2,111²;  the direct route only if max{U'_dir, S_max} < q
(86')  z'_0(x) := w(π(x,0)) − o_x,  z'_a(x) := w(π(x,a)) for a ≥ 1, zero padding;  p'_{t,a,a'} := Σ_{u∈I_t} z'_a(u) z'_{a'}(u)
(87')  |I_t| B'_a B'_{a'} < q/2,  B'_0 := max_{d∈A_64, o∈W} |d − o| = 63,  B'_1 := 32
(88')  E_resp = Σ_t ( Σ_a b^{2a} p̄'_{t,a,a} + 2 Σ_{a<a'} b^{a+a'} p̄'_{t,a,a'} )
(89)   N_pair unchanged
(90')  Σ_x ( P_rng(x) + ζ_norm P'_norm(x) ) = C_rng + ζ_norm C'_norm,
         P'_norm(x) := Σ_{t,a≤a'} ζ_pair^{idx(t,a,a')} 1_{I_t}(x) z'_a(x) z'_{a'}(x),  C'_norm := Σ ζ_pair^{idx} p'_{t,a,a'};
         final check at r_virt with z̃'_0(r_virt) := v_0 − õ(r_virt), z̃'_a(r_virt) := v_a (a ≥ 1)
(92)   Σ_a η^{a+1} v_a = Σ_u Σ_a η^{a+1} eq̃(r_virt, u) w(π(u,a))                (unchanged)
(93')  Σ_x ( P'_base(x) + P_bind(x) ) = C_base + C_bind,  P'_base from (125'); P_bind, C_bind from (92), unchanged
```

**Verifier's claims.**
- v_a is the prover's value for z̃_a(r_virt) (`virtual_evaluations`, one per limb).
- õ is the multilinear extension of o, placed on [N_A] in the order of π and zero elsewhere.
- At the last point r_2 of (93'), the verifier checks the last round against

  (v_W − ũ(r_2))·m_τ(r_2) + v_W·m_tr(r_2) + (γ eq̃(r_virt, r_2) + ζ_bin eq̃_Ibin(r_virt, r_2))·v_W(v_W + 1) + v_W·m_bind(r_2),

  with m_τ and m_tr as in E4 and m_bind(π(u, a)) = η^{a+1} eq̃(r_virt, u).

### 6.2 Proposition G3 [proved here]

**Statement.** Suppose:
- the range check (80) accepts;
- (87') holds;
- the verifier accepts (88'), (90') and (93').

Then, outside the paper's batching and sum-check errors (185), (189):

E_resp = Σ_u (G ŷ − o)_u² over Z, and E_resp ≤ S_max.

This is exactly ‖z‖²_{2,coef} for the response z that the A row reads, which is the quantity Corollaries 10.26 and 10.35(ii) use. It replaces Lemma 10.34, whose statement is about G ẑ (Section 11).

Steps 2, 4, 5 and 6 of the proof are machine-checked [Lean: `leaf_value`, `binding`, `abs_claim_le`, `eq_of_abs_le_of_cast_eq`, `r7_no_wrap`, `abs_response_le`, `shifted_norm_reconstruction`, `g3_reconstruction`; Section 11.2]. Steps 1 and 3 are the paper's probabilistic arguments and are not in Lean.

**Proof.**
1. **Binding.** (92) and (93') bind each v_a to the committed table: v_a = Σ_u eq̃(r_virt, u) w(π(u, a)). This is the paper's argument. The ordinary relation is independent of η_norm, and the binding residual has positive degree in η_norm (text after (93)).
2. **Leaf.** o and plane 0 live on the same domain in the same order, so by multilinearity the multilinear extension of z_0 − o at r_virt equals v_0 − õ(r_virt) (`final_checks.log` part 2). So the leaf of (90') evaluates the true P'_norm at r_virt.
3. **Batching.** Soundness of the sum-check (90') gives C'_norm = Σ_x P'_norm(x). Batching by ζ_pair then makes every claim p'_{t,a,a'} true in F_q, with the paper's (N_pair − 1)/|E| charge.
4. **Lemma 6.4'** (unique lifts).
   - (80) certifies w(π(u, a)) ∈ A_64 = [−32, 31].
   - The verifier computes o_u ∈ [−32, 31] itself. The bound holds for every H_off, because the byte map enforces it.
   - So |z'_0| ≤ 63 and |z'_1| ≤ 32, and by (87') the centred lift p̄' is the integer inner product.
   - The proof in Appendix D.1 uses only these two facts.
5. **Proposition 6.5'.** Σ_a b^a z'_a(u) = z_u^Z. Expanding (z_u^Z)² bilinearly gives that the right side of (88') equals E'_int(ŷ) over Z. Comparison with E_resp ≤ S_max certifies (83').
6. **Representative.** |z_u^Z| ≤ 2,111 < q/2, so z_u^Z is the centred representative of (G ŷ − o)_u. Then ‖z‖²_{2,coef} = E'_int ≤ S_max with equality in the first step, not just the paper's inequality (82). □

### 6.3 Lift bounds against q at C1 [computed, part 3]

q/2 = 2,147,483,598.

| Level | block_len | (0,0): 63·63 | (0,1): 63·32 | (1,1): 32·32 | One block of N_A | Notes |
|---|---:|---:|---:|---:|---:|---|
| L4 | 4,096 | 16,257,024 | 8,257,536 | 4,194,304 | 130,056,192 | U'_dir = 146,024,726,528 ≥ q, so LimbGram |
| L5 | 4,096 | 16,257,024 | 8,257,536 | 4,194,304 | 65,028,096 | U'_dir = 73,012,363,264 ≥ q, so LimbGram |
| T | none | | | | | clear response; integer square sum < 2^45; no lift; no offset |

- The edited no-wrap limit ⌊(q/2 − 1)/63²⌋ = 541,064 exceeds the code's cap of 4,096. So block_len, the number of segments and N_pair are unchanged:
  - L4: 8 segments, N_pair 24, N^norm 26;
  - L5: 4 segments, N_pair 12, N^norm 14.
- The C1 caps are below q and below 2^31, so the paper's E_resp width holds.
- The reconstruction is below N_A·2,111² < 2^63.

### 6.4 The one consistent choice

Write k = (binding shifted ? 1 : 0) + (leaf subtracts ? 1 : 0).
- A shifted binding pins v_0 = z̃_0(r_virt) − õ(r_virt).
- The leaf then evaluates the multilinear extension of z_0 − k·o.
- So the check certifies ‖G ŷ − k·o‖² [computed, part 2: a real degree-3 sum-check of (90') over F_{2^61−1}].

| Binding (92) | Leaf of (90') | k | Certified | Verdict |
|---|---|---|---|---|
| unshifted | subtracts õ | 1 | ‖G ŷ − o‖² | **chosen (R7)** |
| shifted | plain | 1 | ‖G ŷ − o‖² | sound. The prover must then send v_0 − õ |
| shifted | subtracts õ | 2 | ‖G ŷ − 2o‖² | **excluded**: condition C1 of Definition 9.2 fails as written |
| unshifted | plain | 0 | ‖G ŷ‖² = ‖y‖² | **excluded**: as for k = 2 |

**What is wrong with k ≠ 1 [proved here; computed, parts 2 and 3].**
- **The literal hypothesis.** The rows read G ŷ − o, but for k ≠ 1 the check bounds G ŷ − k·o. That is not compatibility condition C1 of Definition 9.2 (line 3965) as written, so Theorem 10.31 and Corollary 10.26 cannot be quoted word for word. The toy shows the literal failure. Under k = 2 it accepts one response whose rows' value has ‖G ŷ − o‖² = 5,146 > S_max = 4,899. The k = 2 verifier accepts it with the per-claim bound of its own convention (B'_0 = 11 in the toy) and also with R7's bound (B'_0 = 7), so the per-claim bound is not what excludes it. An earlier version of the toy used the looser bound 12 without saying so [read: s20 B8]. The chosen convention rejects that response, and it rejects the prover that runs (90') on z_0 − 2o whatever v_0 it sends.
- **Not a soundness attack.** Extraction (Corollary 10.26, Theorem 10.31 and P7) reads only the difference of two sibling responses. Siblings share F_h, and E0 ignores challenge values, so they read the same o^(h). Their rows' difference is G(ŷ^1 − ŷ^0) = (G ŷ^1 − k·o) − (G ŷ^0 − k·o). So ‖z^1 − z^0‖ ≤ 2√S_max for k = 0, 1 and 2 alike, and the collision radius 64·13²·S_max is the same in all three cases. The identity holds for every ring element k and every G [Lean: `sibling_difference`]. Part 2 checks the bound 4·S_max on accepted sibling pairs for each k, with a control in which a different offset per sibling breaks it, and part 3 checks the radius against the key. In a toy, 100,000 trials over k ∈ {0, 1, 2}, plane 1 and another site's vector find no shift that survives the sibling difference [run: s17].
- **Withdrawn.** An earlier version of this section compared (√S_max + 32√N_A)² with the key and concluded that the extracted collision falls outside I(sch). That figure bounds a single response, and no Module-SIS instance of the reduction reads a single response. The conclusion was wrong. Part 3 now prints the figure only as a single-response bound.
- **Completeness gives no reason.** A prover and verifier that agree on any k accept honest proofs (part 2, first loop, passes for k = 0, 1 and 2). Only a mismatch rejects: part 2 shows the convention-N prover rejected by the k = 2 and the k = 0 verifier (6 of 6 each, with the loosest per-claim bound so that the bound is not what rejects), and `completeness-final/accept_toy.log` shows the mixtures rejecting 20 of 20 honest proofs. In real code at 30 variables, a verifier with k = 0 at the norm leaf rejects the honest proof in both implementation arms [run: s01, s02]. k = 0 also inflates the honest energy by about N_A·E[o²], about 1.4% of the L4 cap, which is a cost and not a failure. [run; corrected after `referee-fixes.md`]
- **Consequence.** R7 fixes k = 1 because the quoted theorems need condition C1 of Definition 9.2 as written. That is the only reason. Theorem F uses only k = 1, through R7, P9 and Proposition G3, and none of their proofs uses the withdrawn comparison. A soundness proof for k ≠ 1 might be possible by restating that condition for sibling differences. It is not attempted here.

## 7. G2: the query profile

### 7.1 What the schedule declares (R10)

The profile that S2 is evaluated for:
- (λ_FS, Q_max) = (50, 2^64);
- N_try,h = 4,096 for every response-producing stage;
- the retry policy P_256, with N = 256 root phases;
- the C1 caps.

The schedule digest must bind the first and the fourth (R10); for the first this needs a format change, which is open (Section 2.1). The second is bound today through the plan digest's nonce width (E5). The third is prover policy and is bound nowhere; whether to bind N is open (Section 2.1).

S2 requires Q_max ≥ H_honest:

| Count | Sequential published prover | Edited prover under P_256 |
|---|---:|---:|
| E_plan = 1,715 (C1's plan [run: s12]; the same to three decimals for any E_plan ≤ 2^16) | 2^33.833 | 2^41.614 |
| E_plan < 2^32 (code-only) | 2^34.190 | 2^42.022 |

Q_max = 2^42 is admissible with the plan count, with 0.386 bits of margin, and is **not admissible** under the code-only count. 2^43 is admissible under both, with 0.98 bits of margin over the code-only count. 2^64 is admissible with 21.98 bits of margin [computed, part 4].

A smaller declaration such as (71, 2^43) also satisfies S2 and S3. Its margin is under one bit, so it is not recommended.

The edited count is an upper bound and is loose. It prices every proof-of-work search at 2^19 hashes. With the plan's own counter widths, the hard maximum of proof-of-work probes over 256 exhausted phases is 2^33.848 and the expectation is 2^26.848 [exact: s04, from `referee-fixes/k5_plan_dump.log`]. This document keeps the upper bound.

### 7.2 What (195) and Theorem 10.46 give [computed, part 4; run: s07]

**Inputs.**
- ε_int(sch) = 2^−114.48 for both protocols: between 2^−114.4809 and 2^−114.4793 (P17).
- (195) gives λ_eff = −log2((Q_max + 1)·ε_int).
- The address sum (211) gives ε_int + Q_max·ϵ_max.
  - Without work-predicate credit, ϵ_max = 4095/|E| = 2^−116.0004 exactly. It is the ring-reduction stage at L0 and L1.
  - With the 2^(−g_t) factor that Lemma 10.42 puts into ε_st,t (line 5983), every non-fold weight is at most 2^−128.0003 with the code's targets, the largest weight is a fold coordinate, ϵ_max = 2^−128, and (211) gives 128 − log2 Q bits [run: s07].
  - The paper is not consistent on which of the two it means (Section 13). The declared profile uses neither: it rests on (195).

**The other terms of (F) at C1.**
- Σ Adv_I: the published 35 instances, at the table floor of 169.070 bits or more.
- Δ_setup: the published value.
- ε_dig at Q = 2^64: at most 2^−125 for Q_dig ≤ 2^64.

These are the same for both protocols.

| Q_max | S2, published | S2, edited (plan count / code-only) | (195): λ_eff, published = edited | Edit cost | (211), no credit | (211), with the 2^(−g_t) factor |
|---|---|---|---|---|---|---|
| 2^42 | yes | yes / **no** | 72.48 | 0 | 74.00 | 86.0 |
| 2^64 | yes | yes / yes | 50.48 | 0 | 52.00 | 64.0 |
| 2^80 | yes | yes / yes | 34.48 | 0 | 36.00 | 48.0 |
| 2^128 | yes | yes / yes | vacuous: (Q_max + 1)ε_int = 2^13.52 > 1 | 0 | vacuous | vacuous |

The declared profile (50, 2^64) meets (195) with 0.479 bits to spare. `final_checks.py` also keeps a generous bracket that does not use the ledger of s07, ε_int ∈ [2^−114.538, 2^−114.297]. At its upper end λ_eff is 72.30, 50.30 and 34.30, so S3 holds there too.

### 7.3 The restart policy and the 7.78 bits

**At a fixed Q_max, the restart policy does not change the soundness error.** No term of (F) reads the honest prover's policy:
- ε_int, Δ_setup and I(sch) are properties of the verifier;
- Q is the adversary's count.

The policy enters only S2, so it raises the least admissible Q_max: from 2^33.833 to 2^41.614 with the plan count, or from 2^34.190 to 2^42.022 code-only.

**The 7.78 figure in the referee report** is log2(H(256)/H_seq) = 41.614 − 33.833 = 7.781 bits. It measures the drop in the largest claimable λ_FS when each protocol records its own least admissible Q_max:
- published: 80.65 bits at 2^33.833;
- edited: 72.87 bits at 2^41.614.

The gap is 7.83 bits under the code-only counts. At any common Q_max ≥ 2^42.022, the difference is 0.

### 7.4 A limit the edit does not cause

(189) has the terms k_ring = 4,096 at L0 and L1 over |E|. Together they are 8192/|E|, which is 69.70% of ε_int [exact: s07]. By (215), λ_eff ≤ 116 − log2(Q_max + 1) for both protocols. So (195) cannot certify the 128-bit transcript target of Table 14 at any Q_max: λ_eff is at most 114.48 at Q_max = 0 and 50.48 at 2^64. That target relies on the per-query proof-of-work accounting of Section 10.1, for which the stated bounds "take no credit" (line 4201). This is outside the scope of this document.

### 7.5 The table of 7.2 next to the paper's 128-bit target [read; computed, part 4]

The (195) column of 7.2 and the paper's 128 measure different quantities.
- **The paper's 128 is per hash query, with proof of work priced in.** Table 14 (line 10867) states a "128-bit Module-SIS and 128-bit classical-ROM transcript target". (146) (line 4349) sets g = max(0, 128 + ⌈log2 D_alg⌉ − C), so that 2^−g·D_alg·2^−C ≤ 2^−128 for each protected challenge. The code sets `TRANSCRIPT_SECURITY_BITS: u16 = 128` (akita-params `src/transcript_grinding.rs:16`), documented as a loss factor of at most 2^−128 per hash call (`src/transcript_grinding/challenge_order.rs:94-95`) [read; part 4 checks line 16].
- **The (195) column is an advantage bound at a fixed query budget, with no proof-of-work credit.** The paper says so itself: "The stated bounds take no credit for proof-of-work" (line 4201), and "The budget (195) does not use this factor" (line 4395). Section 10.1's work bound is "not … a complete end-to-end security estimate" (line 9718).
- **The same numbers per query.** −log2 ε_int is 114.48 bits by (195), and −log2 ϵ_max is 116.0004 bits by (211) without credit. The gap to 128 is the work predicate: 4095/|E| = 2^−116.000, and a 12-bit predicate makes it 2^−128.000 [computed, part 4]. With the weights of Remark 10.18 (line 4859), a per-query bound of 2^−128 over Q queries gives about 128 − log2 Q bits, which is 64 at Q = 2^64, for the published and the edited protocol alike. That is the last column of 7.2.
- **The edit costs 0 bits on either scale at equal Q_max.** ε_int, ϵ_max and the work bits are properties of the verifier and the schedule. The edit changes these only through the filter of E7, which can only lower three fold terms of ε_int and leaves its bracket, ϵ_max and the work bits as they are (P16, P17 and 7.3). Only S2, the least admissible Q_max, moves (7.1).
- **Reading (50, 2^64).** It is not a downgrade from 128 bits. It is the same verifier on the advantage-at-fixed-budget scale. The paper requires every schedule to record a pair (λ_FS, Q_max) (line 1885), but neither the paper's text nor the code at 999b59f0 records a concrete pair for fp32: every occurrence in the paper is symbolic [read: a search of the paper for λFS and Qmax and of the code for those names; s07 agrees]. Section 13 lists this for the author.

## 8. Corrections W1 to W3

- **W1** (soundness.md Lemma 2.1(c), the u_t line). The correct statement is as follows.
  - In the site T_h, V = A s, where s are blocks of w^(h).
  - w^(h) contains fold h−1's response digits. They depend on c_{h−1}, an H_FS answer drawn after the key F_{h−1}.
  - At h−1 ≥ 2, they also depend on o^(h−1) = H_off at the same digest d_{F,h−1} with the tag resp, not t.
  - Both are values of functions at inputs other than x = (d_{F,h−1}, t-tag of level h). So V is F_x-measurable on A_x, and the lemma's conclusion holds.
  - "Fixed before the nonce" was false. No soundness step uses the lemma.
- **W2** (soundness.md 3.6, lift route). The offset term is unreduced, Σ_i c_i(X) u_i(X), of degree at most 2d − 2, not "below d". The lifted residual still has degree below 2d_max, so Lemma 7.1 gives k_ring = 2d_max (P4).
- **W3** (scripts).
  - algebra_check.py's `compression` check only recomposes one digit vector. The two-offset binding chain is proved in P5 and checked by `final_checks.py` part 5, with a planted K_2 kernel vector and the inhomogeneous residual u' − u.
  - rows_check.py runs 23 checks, not 24.

## 9. Module-SIS instances and bits at C1 [computed, part 6; bits quoted from the planner]

**Inventory.**
- `pricing/security_published.txt` lists 35 instances (0 to 34). 32 of them are at 169.070 bits. 169.070 is the floor of the code's table, 0.265·638 (`sis/l2_table.rs:86`). It is a certified lower bound for those instances, not a computed minimum. The paper states a 128-bit per-instance floor (line 9163) [read: s14].
- `completeness-v2/planner/L4x1_L5x1.1_Tx1.tsv` is the C1 plan, from the planner at revision 999b59f0 plus the archived probe patch (Section 0, Sources). It reports the same bits and a schedule minimum of 169.070.
- The referee's independent core-SVP estimate with cost 0.265·b gives 174.1, 196.1 and 196.1 for the three ℓ2 instances (`referee_checks.log` part 1).
- A second independent Euclidean estimate gives 173.840, 195.835 and 195.835 at the keys, equal to the code, and 174.635, 196.100 and 202.195 at the exact C1 radii. An unpatched build of the code's estimator gives the same minimum and the same three ℓ2 figures. The ℓ∞ bits come from the code's estimator only [exact and run: s14].

| Instances | Role | Norm bound | Bits |
|---|---|---|---:|
| 0 | root fold A (d 2048, rank 1, width 2560) | ℓ∞ 53,477,172 = 4ωΔ_f | 169.070 |
| 1 to 6 | root B, D, compression maps | ℓ∞ 7, 7, 1, 1, 1, 1 | 169.070 |
| 7 / 14 / 21 | recursive folds 0 / 1 / 2, A | ℓ∞ 507,780 / 507,780 / 126,852 | 169.070 |
| 8 to 13, 15 to 20, 22 to 27 | B, D, compression maps of folds 0 to 2 | B and D: ℓ∞ 15 (folds 0, 1), 31 (fold 2). Compression maps: ℓ∞ 1 | 169.070 |
| 28 | recursive fold 3 (L4) A, rank 7, width 256 | ℓ2² key 2^43. C1 radius 64·13²·776,026,197 = 2^42.932 | 173.840 |
| 29, 30 / 32, 33 | B, D of folds 3 and 4 | ℓ∞ 63 | 169.070 |
| 31 | recursive fold 4 (L5) A, rank 8, width 128 | ℓ2² key 2^44. C1 radius 64·13²·1,603,011,704 = 2^43.979 | 195.835 |
| 34 | terminal A, rank 8, width 128 | ℓ2² key 2^44. C1 radius 64·13²·1,135,350,370 = 2^43.481 | 195.835 |

The edit changes no instance:
- The ℓ∞ radii read Δ_f through sibling differences, in which the offsets cancel (P7).
- The B, D and compression instances read digit differences in the published alphabets (P5).
- The ℓ2 radii read S_max, which Proposition G3 certifies for the response the rows read. The factor 13² in them is the bound ρ(c) ≤ 13, which the exact filter of E7 gives by definition (P18).

L5 at C1 uses 98.56% of its key radius. The cap could rise by 1.46%, to 1,626,496,490, before the key changes [exact: s14, s20]. The estimator is called at the key, so the L5 instance is identical before and after the cap change [read and run: s14].

## 10. Attacks

**Inner offsets** (soundness.md A1 to A9).

| # | Attack | Status |
|---|---|---|
| A1 | Grind nonces or messages for favourable offsets | fails. (F) holds for every fixed aux' (P13). Offset probes are free: H_side and H_off are not counted in Q, and E_0 is keyed on preamble and application messages only, so the 262,528 inner offsets of L0 can be recomputed for any number of candidate commitments with no H_FS query. Steering enlarges the set of statements that pass one challenge, which no term of ε_int reads [exact toy: s17] |
| A2a | Choose digits after seeing u | fails. P7 extracts s with A s = t* |
| A2b | Offsets read from the proof, or fixed after α or c_h | break without R2/R6. Blocked |
| A3 | One commitment under two offsets | proof failure without R1/R3 (residual u' − u). Blocked |
| A4 | Batched or chunked openings | fails with R3. Chunking is absent |
| A5 | Offsets on an offloaded setup path | out of scope (no offloaded edge). R1 |
| A6 | Free nonce rule, backtracking | soundness unaffected. It enters S2 only. The declared Q_max = 2^64 covers P_256 with 21.98 bits of margin (Section 7.1) |
| A7 | Offset tag equal to a challenge stream | blocked by the separation of P2, which is by the first 32 input bytes and needs R11 |
| A8 | Lift versus quotient-free target form swapped | completeness hazard. The verifier's fixed form is sound |
| A9 | Family or version substitution | blocked by R4, R10 and PROTOCOL_VERSION 9 |

**Response offsets** (soundness-fprime.md 1 to 10).

| # | Attack | Status |
|---|---|---|
| F1 | Grind for a favourable o | fails. (F) holds for every fixed aux' (P13). Offset probes are free: H_side and H_off are not counted in Q |
| F2 | Gap between the range test on y and the cap on z | closed by R5 and Proposition G3 |
| F3 | Lift overflow through a large block | blocked: block 4,096 with margin 2^7.0 (Section 6.3), and R7 |
| F4 | Sibling offsets mismatched by a late key | blocked by R6 (Section 5.4) |
| F5 | Offsets at an offloaded fold | out of scope. R9 keeps σ_S unchanged |
| F6 | Offset fixed after α | blocked by R6 |
| F7 | Reduced versus unreduced target | completeness bug only. Realization (b) reduces automatically |
| F8 | Offset keyed without the nonce | completeness failure only |
| F9 | E_resp above q on the direct route | blocked: the direct route is inadmissible at L4 and L5 |
| F10 | Window corner \|ŷ_0 − o\| = 63 | inside (87'). No gain |

**New attacks.**

| # | Attack | Status |
|---|---|---|
| N1 | Offsets from the sponge state (clone-squeeze) | not proved sound (Section 5.1). Excluded by R6 |
| N2 | Digest that includes messages after the site | break of the ℓ∞ radii (Section 5.4). Excluded by R6 |
| N3 | Non-terminating sampler | the maps are not total for every aux (Section 5.4). Excluded by the 8-word cap |
| N4 | Double subtraction (k = 2) or none (k = 0) | not a soundness break: sibling differences cancel k·o, so the radius is unchanged. It breaks condition C1 of Definition 9.2 as written, so the quoted theorems do not apply word for word (Section 6.4). Excluded by R7 |
| N5 | Q_max below the honest count, for example 2^42 under the code-only count | (F) still holds for Q ≤ Q_max, but S2 fails, so the declared λ_FS would not cover provers as strong as the honest one. Excluded by R10 (2^64) |
| N6 | Adversary finds H_side collisions | harmless: P13 holds for every aux' (Section 5.3) |
| N7 | Prover-supplied digest or offsets | the verifier recomputes both (R2). Reading them from the proof is A2b |
| N8 | Copy without its digest, a commit that installs the sponge alone, or a missing nonce absorb | offsets reused across attempts, or a prover d that differs from the verifier's: a completeness failure, or honest rejection. R6 requires copying d and installing it at commit [computed, part 1] |
| N9 | Session identifier equal to T_SIDE or T_OFF | A2 fails for that host: with the identifier T_OFF and 104 chosen bytes, the first squeeze of H_FS equals an H_off stream [run: s09, s17]. On a caller's channel the host chooses the identifier, not the prover. Excluded by R11 |
| N10 | u_e read as two different vectors by its two rows (an indexing slip, such as Pack order against the (g, c, i, t, u) order at L0 and L1) | a verifier with this bug accepts an evaluation shifted by Σ ω (u − u') and rejects the true one. It is the one place where an indexing slip is a wrong-statement bug and not only a rejection [argued: s17, algebra on E3, no experiment]. Excluded by R3 |
| N11 | Absorb calls split differently, or an empty absorb stepped, on one side | the sponge sees no difference and d does. Honest prover and verifier then disagree on d: a completeness and interoperability failure, not a soundness one. Closed by the digest unit of E0 |

**Red-team runs** [s17]. Nine attack directions against Theorem F were tried with toys: steering offsets by grinding, offsets known before a later message, mixed conventions or planes, wrap-around mod q, the sampler's fallback, a digest that omits or reorders a message, offsets against the challenge filter, the terminal stage, and replay across versions. None breaks the theorem. The positive controls fire: a late key (N2) lets 24 bad statements pass two challenges and gives a sibling difference of 4,147 > 4,095, and at modulus 12,289 a table of true energy 15,852,839 is certified at energy 29, so (87') is the check that matters. Every experiment is a toy.

## 11. What is and is not established

**Proved here** (with the script checks named in each step):
- P1, P3 to P10, P12, P16 and P17;
- P14 and P15 relative to the quoted theorems, by replaying the one-claim branch of the proof of Theorem 10.46 for sch';
- Proposition G1.4 (Theorem 10.17 for stages that read offsets from aux', with Good equal to every environment);
- the side-digest collision term 0;
- Proposition G3 and the 2×2 table, with the corrected reason for excluding k ≠ 1 (Section 6.4: condition C1 of Definition 9.2 as written, not a radius outside I(sch) and not completeness);
- the identity of the two bounds as expressions at every Q_max, with ε_int at most the published value and in the same bracket (P17);
- the role of the restart policy;
- W1 to W3.

There is no reduction of sch' to the paper's protocol, and none is possible: the unedited verifier rejects primed rows. Offsets are absorbed as functions in the auxiliary environment aux', which Definition 10.16 lets every map read. Every Akita-specific result on the one-claim path of Theorem 10.46 is re-proved in primed form. The referee checked that this list is complete [read: s06]: Lemmas 4.3, 6.4, Proposition 6.5, Lemma 7.1, Theorem 7.4, Lemma 10.23, Corollaries 10.25, 10.26 and 10.35, Proposition 10.29, Theorem 10.31, Corollary 10.32, Lemmas 10.34 and 10.42, Proposition 10.44, and the setup and Module-SIS steps of Theorem 10.45.

**Quoted and not re-proved** (hypotheses checked in the step named; each quotation was checked against the paper by s08, table rows 1 to 44):
- Section 7: Lemma 7.1, Lemma 7.3 and Theorem 7.4 (P4). Lemma 7.1 is quoted with the offsets read as public columns of the witness.
- Appendix D.1: Lemma 6.4 and Proposition 6.5 (P9), in the restated forms 6.4' and 6.5' of Proposition G3. Their statements do not apply as written, because z'_0 is not a digit plane. The proof in D.1 uses only the bound and bilinearity.
- Section 10:
  - Lemma 10.2 and Lemma 10.14 (P13);
  - Theorem 10.17 (P13);
  - Lemma 10.20 (P16);
  - Lemma 10.23 (P6);
  - Corollaries 10.25 and 10.26 (P8, P9);
  - Corollary 10.35(ii) (P9), quoted with Proposition G3 in place of Lemma 10.34 in its proof;
  - Lemma 10.28 (P8);
  - Proposition 10.29 (P11);
  - Theorem 10.31 and Corollary 10.32 (P7);
  - Theorem 10.36 and Lemma 10.37 (P17);
  - Lemma 10.42 (P10);
  - Proposition 10.44 (P12);
  - Theorems 10.45 and 10.46 (P14);
  - Lemma 10.47 (P15);
  - Corollary 10.48 (Section 7).
- **Lemma 10.34: not quoted.** Its statement is about G ẑ and is replaced by Proposition G3. Only its error count (185) is used, unchanged. As stated it would certify ‖G ŷ‖², the excluded k = 0 convention [read: s08 I1].
- Elsewhere: Definition 9.2 (P14), Figures 4 and 5 (P3, P4), and the bound (36) on Δ_setup.
- The Module-SIS bit estimates come from the planner. The earlier referee and s14 cross-checked the three ℓ2 instances independently. The ℓ∞ estimator was not reimplemented.

**Steps of the paper that are sketches or model choices, inherited by both protocols** [read: s08]:
- The duplex sponge is modelled as a random oracle on message keys, with no error term (lines 4678 to 4683).
- The coordinate-stream model of the fold-challenge stage differs from the code (P14, Section 13).
- Lemma 10.42 and Proposition 10.44 are stage-by-stage sketches (lines 6020, 6074). P10 and P12 inherit that level of detail outside the steps they redo.
- Lemma 10.14(ii) and Appendix E.1 rest on the sampling game of the paper's reference [43], which is cited there.

**Out of scope at this schedule.** The edit is specified and proved for the direct schedule only.
- Setup-offloaded schedules (`fp32_dense_recursive`, Lemmas 9.1 and 10.39 with offset partial openings).
- Chunked folds (Section 11, Theorem 11.2 with primed aggregate rows).
- Schedule families (Theorem 10.52) beyond the digest requirement R10.
- The quantum random-oracle model.
- Completeness, which is completeness-final.md's subject (Theorem 8.1). Completeness for requests chosen with oracle access is treated in the section on adaptive requests there (Theorem A and Proposition B of swarm s10, not refereed). The estimate of soundness.md flag F3 is not used and is wrong for the edit [proved: s10].
- Proof-of-work-credited security (Section 10.1).
- Moduli other than q = 2^32 − 99: the Z_q sampler is defined for this q only.

**Assumed.**
- A1: the paper's random-oracle model for H_FS, H_setup and H_dig.
- A2: the paper's namespace convention, extended to H_side and H_off. Its instantiation is one sponge function with inputs separated by their first 32 bytes, and it needs R11. The reduction to a random Keccak-f[1600] quotes the sponge indifferentiability theorem from memory and does not write out the composition step (Section 0, G4).
- A3: Module-SIS hardness at the planner's estimates.
- A4: the honest counts. They enter S2 only, and at 2^64 they hold with 21.98 bits of margin.
- The paper's model of the fold-challenge stage (extraction condition E2 of Definition 9.2).
- **Filter premise (new with E7).** The implemented predicate at L4, L5 and T equals {ρ(c) ≤ 13} on the shell. P17 and P18 use only that every accepted challenge has ρ(c) ≤ 13 and that every challenge of the published family is accepted. No code implements the exact predicate, so this is a premise about a future implementation and not a checked fact. An implementation that accepts a candidate with ρ(c) > 13 breaks the radii of P18.

**Not established, and not caused by the edit.** A 128-bit Fiat-Shamir level under (195) for either protocol (Section 7.4).

**Not established for the edit.**
- The separation bound |169 − |c(ω)|²| ≥ 792^-63 of E7 is argued and checked on samples. It is not in Lean. R12 relies on it only for the claim that a 640-bit evaluation always decides. The rule "undecided MUST abort" keeps soundness if the bound were wrong: the filter then fails closed.
- No run exercises the exact branch. The 47 vectors of `lean-plan/annulus/witness.json` are candidates the two filters decide differently; no vector with ρ just above 13 exists yet [run: s23].
- That the encoding of every Akita message fixes its absorb calls and that a sponge address determines the list of messages (E0, P1). The first is needed for the honest prover and verifier to agree on d. The second is the key injectivity that A1 assumes for the real sponge. Neither was verified message by message [read: s17 I3; s09 lists A1's key injectivity as not checked].
- Soundness of any implementation. The tamper and negative-control runs of Section 11.3 are tests, not proofs.

### 11.1 Verified by

Each line says what an independent swarm report checked in this document at commit efbd142fd, before the merge of 24 December, unless the line says otherwise. s05 and s06 have not read the revision of 25 December. Reports are `swarm/<id>/report.md`.

| Report | What it checked | Result |
|---|---|---|
| s06 referee, end to end | Section 0; E0 to E5; P1; P2 (conditional on A2); P3; P4; P6 to P13 with G1.4 and G3; P16; Sections 5.1, 5.3, 5.4, 6.3, 6.4; the arithmetic of Section 7. Redone exactly: the offset totals, the three ℓ2 radii, the L5 cap, the counterfactual radii, ε_dig ≤ 2^−125 | no soundness break. Wrong as written: Theorem F (two points), P5 step 3. Gaps: P15, A2. Label overstated: P14. All fixed here. Not checked by s06: ε_int, S2 counts, Module-SIS bits, the code citations, the paper's own proofs |
| s08 quoted results | all 44 paper results used by the two documents: quotation accurate, hypotheses met in the edit at C1, proof affected or not (`checks.py`, 26 PASS) | no quoted result fails. I1, I2, I3, I4, I6, I7, I8 concern this document and are applied (I5 concerns completeness-final.md) |
| s07 ε_int | ε_int term by term from 519 plan runs and the code's challenge ledger, 64 of 64 parameters; the same script on the C1 plan gives identical output | 2^−114.48; four corrections to P17 and Section 7, applied |
| s09 oracle independence | the three Keccak constructions against the real crates (`xdom.log`, 8 PASS; `cost_and_prefix.log`, 8 PASS); every place the proofs use independence | no break. The stated ground for A2 was wrong in one point and R11 was missing; both fixed here |
| s17 red team | nine attack directions with toys (11 and 14 real checks), positive controls firing | no break of Theorem F. I1 to I4 applied. One direction undecided at the text level (the digest unit), closed here by E0 |
| s20 normative specification | the two documents and the two toy scripts against each other and against the paper, item by item (`spec.md`) | five wording errors or contradictions (B1 to B5), applied. Open choices B9 to B16: closed in E0 and E1 or listed in Section 2.1 |
| s03 oracle vectors | E0 in two independent implementations with byte-identical vectors; the sampler laws exactly; agreement with part 1 of `final_checks.py` (`props.log`, 41 PASS) | every sampler figure confirmed. O1 to O9, O11, O12 adopted; O10 was open then and is closed by s22 (Section 2.1) |
| s22 inner offsets (after the merge, 25 December) | the inner offsets of variant Q in real code on top of the second arm; 15 logged runs at 30 variables; the E0 reference vectors of s03 | honest proofs verify; controls reject; O10 and two more choices fixed (Section 2.1); sizes and verify time measured (Section 11.3). It did not read this document's proofs |
| s23 exact-filter referee (after the merge, 25 December) | the exact filter against P14, P17, P18 and Section 9; the no-tie fact; the separation bound on samples; the 47 witness vectors (`check4b.py`) | no soundness objection to the exact filter. Wording list applied in E7, R10, R12, the table of Section 3, P14, P17, P18 and Section 13 item 9 |
| s14 size and security | the three size figures, section by section; Module-SIS radii and bits at C1; the probe patch against an unpatched build | numbers hold; wording changed (Section 0, Section 9) |
| s16 Lean algebra | the row, norm and fused-claim algebra (Section 11.2) | 42 theorems, no defect in the algebra |
| s01, s02 implementations | parts of the edit in real code at 30 variables (Section 11.3) | honest proofs verify; controls reject; specification gaps applied in E0, E4, E5, E6 |
| s04 restart policy | P_256 on the unedited protocol with an unpatched verifier | 22 restarted proofs verify; no verifier change needed |
| s12 codec and plan | E_plan, attempt order, nonce width | E_plan = 1,715; C1's plan equals the published plan |

The completeness-side reports (s05, s10, s11, s13, s15, s18, s19) concern completeness-final.md. From them this document takes only the rounded figures of Section 5.3 (s05, certified table of s19) and the pointer to adaptive requests (s10).

Three of the former 69 checks of `final_checks.py` were true by construction [read: s06]. Two were replaced by real checks (siblings under two oracle tables; the sibling bound with a control) and one was removed in favour of the Lean theorem `leaf_value`. The toy's per-claim bound is now R7's formula [read: s20 B8]. Part 1 now compares the real leading bytes [s09, s17].

### 11.2 Machine-checked in Lean

Three Lean files are named here. All are checked from `research/akita-completeness/` with `lean-check.sh`, exit 0, with no `sorry` and no added axiom. A fourth body of Lean work, `offset/lean-plan/`, was added on 25 December. It covers the abort bound of completeness-final.md (its section "Lean status") and is not used by the soundness proof. Nothing in `lean-plan/` states or proves Theorem F, P17, P18 or the no-tie fact and separation bound of E7.

| File | Covers | Used by this document |
|---|---|---|
| `lean/OffsetDigits.lean` | the digit laws of balanced decomposition with an offset | not used by the soundness proof |
| `swarm/s15-lean-probability/Chain.lean` (29 theorems) | the probability skeleton of completeness-final.md | not used by the soundness proof |
| `swarm/s16-lean-algebra/Accept.lean` (42 theorems) | row, norm and fused-claim algebra, over any commutative ring unless stated | see below |

What `Accept.lean` covers of this document [Lean: s16]:
- **P4, honest-prover part and U3 algebra.** The edited rows (104')/(104''), (103''), (105')/(106')/(47') and (100')/(101') hold if and only if the unedited rows hold for G t̂ − u and G_z ŷ − o, for arbitrary matrices A, G, G_z (`row_inner`, `row_inner_iff`, `row_eval`, `row_chain`, `row_scalar`). Plane-0 subtraction removes g_0·o exactly once for any gadget row (`plane0_recompose`). The shifted relation term (`relation_shift`).
- **P7.** The sibling difference cancels k·o for every ring element k and every G (`sibling_difference`). The sibling squared norm is at most 4S (`sibling_norm`).
- **Proposition G3, steps 2, 4, 5 and 6.** The leaf evaluates z_0 − (s + l)·o (`leaf_value`); the binding (92) (`binding`); the claim bound and the unique lift when 2B < q (`abs_claim_le`, `eq_of_abs_le_of_cast_eq`); 2·4096·63² < q (`r7_no_wrap`); |z_u^Z| ≤ 2,111 (`abs_response_le`); the reconstruction (88) for any plane count, partition and ring, and with k·o on plane 0 it equals Σ((G ŷ)_u − k·o_u)² (`norm_reconstruction`, `shifted_norm_reconstruction`, `g3_reconstruction`).
- **Section 6.4.** The k-dependence of the certified quantity and the k-independence of the sibling difference, as above.
- **(125').** The fused claim with coefficient (γ·eq̃ + ζ_bin·eq̃_Ibin), with and without the binding (`fused_claim`, `fused_claim_no_binding`).

Not in Lean: steps 1 and 3 of Proposition G3, which are probabilistic; P1 to P3, P5, P6, P8 and P10 to P19; Proposition G1.4; every statement about the paper's extractor; that the code's digit loop and gadget match the Lean definitions. G_{−2} is read in Lean as weights 2^a with digits {−1, 0}. The bound |digit − o| ≤ b − 1 needs o inside the digit window, so it does not apply at L2, where W_2 spans two base-16 digits. No check uses it at L2 [read: s16].

### 11.3 What runs in code, and what does not

All runs are at Akita revision 999b59f0, fp32 dense, release builds.

**Runs.**
- **Restart policy on the unedited protocol** [run: s04]. P_256 without offsets, on the published rows at 20 and 30 variables. Unforced, its proofs are byte-identical to the unedited prover's (6 proofs). After 1 and 3 forced restarts at each level, 22 proofs verify with a verifier built from the unpatched revision, and a one-bit change is rejected. 256 exhausted phases abort cleanly. Only forced restarts ran: every stage admitted nonce 0 in every run.
- **Side digest, offset oracle, response offsets at L2 to L5 with verifier subtraction, PROTOCOL_VERSION 9, at 30 variables** [run: s01, s02, two independent patches]. Honest proofs verify on random, all-zero and structured inputs. The E1 response-site counts and windows are reproduced. The per-claim bound uses B'_0 = 63, and the leaf subtracts õ(r_virt) once.
  - Controls: a verifier with k = 0 at the norm leaf rejects the honest proof, and so does a verifier without ũ in the relation term; a prover adding no offsets is rejected; 4,420 of 4,420 (s01) and 61 of 61 plus 12 of 12 (s02) bit flips are rejected.
  - Workspace tests pass after the pinned answers for version 9 are updated (2,123 and 2,121 passed, 0 failed).
- **Restart with response offsets** [run: s02]. Forced exhaustion at L3 for 2 phases and at T for 1 phase gives verifying proofs; at L1 for 256 phases the prover aborts with no output. Only stage exhaustion restarts in that patch.
- **Reference vectors for E0** [run: s03], on synthetic messages.
- **The toys** (`final_checks.py` parts 1, 2 and 5, `soundness-fprime/rows_check.py`, `completeness-final/accept_toy.py`) cover one fold over small rings or fields. None runs a schedule or a C1 parameter set. `accept_toy.py` has the objects t, e, H1 and resp only, so no (105'), no (47'), no scalar row, no lift route, no L2 window and no root loop. `final_checks.py` part 1 derives o^(4), u_t^(5) and u_e^(4) only [read: s20 B7].

- **The inner offsets of variant Q, with everything above, as one piece** [run: s22, one patch on top of the second arm, `swarm/s22-inner-offsets/fprime-full.patch`]. This is the edit without the exact filter of E7. At 30 variables, C1, release build:
  - Honest proofs verify on four inputs (random seed 1, random seed 2, all-zero, dig64). Every run reports 29 sites, 619,520 inner offsets and 245,760 response offsets, equal to E1.
  - Verifier controls: a verifier that skips one subtraction rejects the honest proof, for each of the seven row families (Inner, Consistency, ScalarOpening, Outer, OuterChain, Opening, OpeningChain). A verifier whose scalar rows read u_e in another coordinate order than the consistency rows rejects (R3).
  - Prover controls: a prover that omits one inner offset is stopped in 25 of 25 (level, object) cases. It is stopped by its own final check, not by the verifier. A verifier-side rejection of a proof from a prover that omits an offset and also skips its self-check was not run.
  - Tampering: 61 of 61 byte changes and 12 of 12 response-limb changes are rejected.
  - Forced restarts: stage exhaustion at L0, L1, L3 and the terminal, and a forced field-pool failure at L0 and L2, give verifying proofs. Exhaustion at L1 for 256 phases aborts with no output.
  - Workspace tests: 2,122 passed, 0 failed, 19 ignored. Three of them are the reference-vector tests of E0 (17-digest chain, 25 Z_q sites, 8 response-window sites).
  - The lowest balanced digits of the inner objects are consistent with uniform on every input (33 chi-square cells, largest outlier p ≈ 0.03). With the inner offsets zeroed they are not, already on random input for u_e at L0.

**Sizes and verify time** [run: s22].

| Input | Unedited (version 8) | Inner offsets zeroed | Full edit without the exact filter |
|---|---:|---:|---:|
| random seed 1 | 70,788 | 70,760 | 70,726 |
| random seed 2 | 70,757 | 70,759 | 70,767 |
| all-zero | 68,507 | 70,730 | 70,727 |
| dig64 | 70,715 | 70,746 | 70,758 |

- On random and dig64 inputs the edit is within 62 bytes of the unedited protocol, in both directions. On the all-zero input it is 2,220 bytes larger: the unedited protocol's data-dependent saving disappears. That loss is already present with response offsets alone (70,730).
- Verify time is about 46 ms, against 8 ms for the unedited binary on the same input. The second arm (response offsets only) measured about 16 ms. The verifier derives u_e twice at trace levels, once per row. Whether the time can be recovered was not examined. Peak memory is about 8.6 GB.
- These are four inputs and one machine. They are measurements, not bounds.

**Not implemented.**
- The exact challenge filter (E7, R12). Every run above uses the fixed-point predicate of the code. No run is evidence for or against the exact filter.
- The restart event "tensor factor zero". The code has no zero test on the tensor factor (Section 13, item 8).
- The restart on a field-pool failure is wired only for draws through `grinded_ext_challenges` [run: s22]. s22 reports that draws inside sum-check rounds bypass it and cites `crates/akita-sumcheck/src/proof_stream.rs:499` and `:641`; those two lines are inside the test module of that file, which starts at line 346 [read, at 999b59f0]. completeness-final.md Section 9 records this. Whether the single-challenge path `grinded_ext_challenge` restarts was not checked.
- A restart from a real rejection. Every restart that ran was forced.
- The schedule-digest binding in a real format (R4, R10). One arm appended 84 bytes to the instance descriptor.
- C1 through the planner. One arm did not apply the cap. The other changed the L5 cap in the 30-variable row of the schedule artifact by hand; the planner and the Module-SIS audit were not rerun on that artifact. The C1 plan figures come from the probe patch (Section 0).
- Inner offsets outside the run configuration: a chunked witness, multi-claim groups at 30 variables, a compression chain with other than two maps (rejected with an error), and fields other than q = 2^32 − 99 (the patch derives no inner offsets there and runs with response offsets only, without a warning).
- The direct norm route under offsets (84'), which this schedule does not use.
- The non-default builds (`transcript-blake2b`, `keccak256-digests`). Their known answers are stale since the second arm.

**The edit with the exact filter has never run.** The edit without it has run as one piece (s22). The planner figures come from revision 999b59f0 plus the archived probe patch, which is neutral with its flags off [run: s14].

## 12. Files and reruns

| Path | Content |
|---|---|
| `offset/soundness-final.md` | this document |
| `offset/soundness-final/final_checks.py`, `.log` | 88 checks, exit 0 (`python3 -I final_checks.py > final_checks.log`). Parts: (1) offset derivation; the real leading 32 bytes of every hash input against T_SIDE and T_OFF (R11); the digest unit (absorbed form, empty absorb, call boundaries, preview and commit, search copies); siblings under two oracle tables; (2) toy shifted norm check with a real sum-check, four conventions with R7's per-claim bound, the literal failure of condition C1 of Definition 9.2 under k = 2, the sibling bound under every k with a late-key control, and the honest prover rejected under k ≠ 1; (3) C1 lift bounds, the two code sites of the R7 bound, and the ℓ2 radii against the keys; (4) ε_int term by term against a generous bracket, (195), (211) with and without work credit, S2 with E_plan = 1,715, the 7.78 bits, and the per-query figures of 7.5; (5) compression chain; (6) Module-SIS inventory. It reads the pristine sources under `~/.cargo` |
| `offset/swarm/<id>/report.md` | the swarm reports (twenty at the merge of 24 December, plus s22 and s23); `swarm/DECISIONS.md` records how they were merged |
| `offset/swarm/s03-oracle-vectors/` | reference implementations and vectors for E0 |
| `offset/swarm/s16-lean-algebra/Accept.lean` | the Lean file of Section 11.2 |
| `offset/swarm/s01-impl-a/fprime.patch`, `s02-impl-b/fprime.patch`, `s04-restart-policy/restart-policy.patch` | the code of Section 11.3 |
| `offset/fixes-final/CHANGES.md` | the change list for referee-final.md |
| `offset/fixes-final/CHANGES-2.md` | the change list of 25 December 2026 (Lean slices, exact filter, inner-offset implementation) |
| `offset/swarm/s22-inner-offsets/` | `fprime-full.patch`, `o10-formulas.txt`, the run logs and the report of Section 11.3 |
| `offset/swarm/s23-exact-filter-referee/` | the referee report on the exact filter and its check scripts |
| `offset/lean-plan/` | the Lean development for the abort bound of completeness-final.md; not used here |

Rerun on 2026-12-24 after the swarm merge: `final_checks.py`, exit 0, 88 PASS. `swarm/s03-oracle-vectors/python/props.py` still passes against the edited script (41 PASS). Earlier on 2026-12-24, all with exit 0:
- `soundness/cost.py`, `soundness-fprime/rows_check.py`, `soundness-fprime/sis_fprime.py`, `soundness-fprime/qmax.py` and `referee-soundness/referee_checks.py`: output byte-identical to their stored logs;
- `soundness/algebra_check.py`: it has no stored log.

## 13. Findings about the paper and the code, for the author

None of these is caused by the edit. Each is stated as far as the named report established it. Item 9 was added on 25 December 2026.

1. **The fold-challenge stream model differs from the code** [read: s08 I4; seen also by s07]. The paper says "coordinate u of a fold challenge reads its draws from its own coordinate stream … No stream depends on the answers of another" (lines 4277 to 4283), requires it in extraction condition E2 (lines 3990 to 3996), and uses it to call the stage indexed (lines 5965 to 5968). The code at 999b59f0 squeezes one message per group from the sponge and, for a filtered family (L4, L5 and T), takes the first accepted candidates of one pool (`akita-challenges/src/sampler/stream.rs:1-30`; `akita-transcript/src/proof_stream.rs:45-50`). So neither the published protocol nor the edit meets E2 as written. If the stage is read as one flat stage with error ε_cw,h per queried key, (210) is unchanged, and ϵ_max in (211) is unchanged at this schedule [exact: s08]. That reading is argued, not proved: the conditional-sampling condition of Lemma 10.14(ii) was not shown for the pooled message.
2. **Corollary 10.48 cites a "transition closure of Section 12.2" that does not exist** [read: s07]. Line 6429 says the ceiling (215) is enforced by it. "closure" appears nowhere else in the paper, and Section 12.2 mentions neither (195) nor a Fiat-Shamir budget. Nothing in the paper or the code enforces (195) for fp32.
3. **Proof-of-work credit is stated three ways** [read: s07]. Line 4201 says the stated bounds take no credit for proof-of-work. Line 5983 builds the factor 2^(−g_t) into ε_st,t, which Theorem 10.46 uses as the address weight in (211). Line 4393 says a protected stage "may" enter (211) with that factor. The two readings of (211) differ by 12 bits at this schedule (Section 7.2).
4. **No (λ_FS, Q_max) is recorded for fp32** [read: s07, and this document's own search]. Line 1885 requires every schedule to record the pair. Every occurrence in the paper is symbolic, and the code at 999b59f0 has no field for it. Table 14's "128-bit classical-ROM transcript target" is a per-query figure that (195) cannot express: λ_eff is at most 114.48 at Q_max = 0 and 50.48 at 2^64 (Section 7.4). The paper does not say which reading Table 14 means.
5. **The paper's size table and the catalog row are different schedules** [read: s14]. The paper's tables list 61.0 KB for 2^35 bits over p32, direct (lines 7215 and 11044), and its Table 2 schedule has block counts 110, 54, 14, 11, 9, 5. The row analysed here has 110, 30, 12, 8, 7, 5, and its planner maximum is 73,231 bytes. Likewise the paper states a 128-bit per-instance Module-SIS floor (line 9163), while the code's tables enforce 169.07 = 0.265·638.
6. **Adaptive completeness is not addressed** [read: s10]. Definition 3.6 (line 1670) and Theorem 10.9 quantify over fixed requests, and Corollary 10.51 assumes independence of the setup. The unedited protocol has the same open question. What is proved for the edit is in completeness-final.md.
7. **A verifier needs the spongefish feature `yolocrypto` to read the sponge** [read: s01, s02]. In spongefish 0.8.0 the sponge field of the verifier state is public only under that feature, and jolt-transcript's `FieldTranscript` is sealed to its own sponges. Both arms enabled the feature and re-implemented the challenge draw over `ChallengeCodec`. That re-implementation needs review against jolt's own draw.
8. **The code omits the paper's θ_g ≠ 0 rejection** [read: s04; confirmed at 999b59f0 by the final check, s21]. The paper's tensor-reduction verifier "rejects if any θ_g is zero" (lines 2477 to 2479; Figure 4 step 0, "V checks θ_g ≠ 0", line 2794), and the fused scalar row relies on it: both sides of (98) are multiplied by the factor, "which the tensor-reduction verifier has checked to be nonzero" (lines 3233 to 3236). The code computes the factor and never tests it: the prover at `akita-prover/src/protocol/prove/opening_reduction.rs:130-153`, the verifier at `akita-verifier/src/stages/opening_claims/extension_claim.rs:419-450`. Its later uses are multiplications only (`stages/opening_claims/mod.rs:64-79`, `fold/terminal.rs:164-180`, akita-params `src/layout/opening_layout.rs:266`). With θ_g = 0 the scaled row no longer constrains that group's opening digits: its left side is 0 whatever ê is, and the target is the prover's own final claims. What this costs the published protocol's soundness was not analysed here. The edit's specification keeps the paper's check, and completeness-final.md Section 6.3 treats both verifiers.
9. **Three different accepted families at L4, L5 and T** [read and run: s23, Section 13 of its report]. (a) The paper's fixed-point predicate uses ε = 4 and r = 124 (lines 9454 to 9459 and 9562 to 9567). (b) The code uses `eps_root` = 1 and r = 31 (`akita-challenges/src/op_norm.rs:218`). (c) The header of the same file states the exact filter, "accept(c) iff gamma_D(c) <= T" (`op_norm.rs:1, 10`), while the implementation rejects the candidates it cannot decide (`accept_strict_parts`, line 232). The three sets differ on a thin band of candidates near ρ = 13. The code's accepted set is also not invariant under multiplication by X^v, although ρ is: 47 shell elements are accepted at some shifts and rejected at others (`lean-plan/annulus/witness.json`) [run: s23 `check4b.py`]. The exact set {ρ(c) ≤ 13} is the canonical one: it is what the code header states, it is invariant under X^v, and it has no tie on the shell (E7). The edit adopts it. This is not a soundness error: each such set satisfies the sandwich (290), so it lies in {ρ ≤ 13} and contains the family of Theorem H.2 [read: s23]. For the completeness proof they are not (completeness-final.md Section 7).

Further observations from the reports, none needed by Theorem F:
- The code prices the ring-reduction challenge α at 2d − 1 on every level, so 255 at L2 to L5, where the paper gives k_ring − 1 = 127 [run: s07].
- The paper's abort cause (2), a vanishing tensor factor (line 4402), has no test in the code's prover or verifier [read: s04].
- spongefish 0.8.0 does not let a prover state be copied or its argument string truncated, so a restart must rebuild the channel [read: s02, s04].
- The duplex sponge does not bind input length: absorbing "abc" and "abc" followed by five zero bytes squeeze the same bytes from the zero state [run: s09]. This bears on A1, the key injectivity of the transcript, which no report checked.
- **Option: harden the separation from H_FS** [s17]. Use for the offset functions a function whose first permutation input cannot be a transcript first block, for example SHAKE128 (rate 168 bytes) with a non-zero tag byte in positions 136 to 167. It is on paper only. This document keeps R11 instead.
- **Option: drop the digest (design B of s09).** Key SHAKE256 by an injective encoding of the full absorbed prefix instead of by d. The completeness-side collision term becomes 0 and the count of digest steps is no longer needed. The price is rewriting and rerunning the checks. It is on paper only. This document keeps the three-function design.
