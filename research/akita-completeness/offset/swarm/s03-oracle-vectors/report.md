Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

ISSUES

`report.md` was NOT written: the harness refused the write ("subagents return findings as text, not report files") and I did not work around it. This hand-back is the full report; paste it into `offset/swarm/s03-oracle-vectors/report.md` if you want it on disk. Code, vectors and `props.log` are on disk.

Base commit efbd142fd. Akita revision 999b59f0 (read only via `git show HEAD:`). Writes only in `offset/swarm/s03-oracle-vectors/` and `/tmp/akita-swarm/s03-oracle-vectors/` (cargo target).

## Possible errors (top)

1. **No error found in soundness-final.md or completeness-final.md inside this slice.** [exact] Every sampler figure they state is confirmed (table below).
2. **E0 is not a complete byte-level definition; two gaps decide whether honest prover and verifier get the same digest.** [read]+[run] "Every absorb of a byte string m" fixes neither the message boundaries (O2) nor what an empty absorb does (O3). The sponge cannot tell the alternatives apart (spongefish 0.8.0 `duplex_sponge.rs:390-394`, test `absorb_is_associative`), but d can: split, joined and split-with-empty give three different digests. Completeness Lemma 3.2 ("V updates d on exactly the same absorbs") holds only once these are fixed.
3. **The H_dig input set is not prefix-free.** [exact] The creation input T_DIG (32 bytes) is a proper prefix of every step input. Neither proof claims prefix-freeness and Lemma 1.1 separates the two by length (32 vs at least 72), so nothing breaks; it should be stated or removed (O1).
4. **Older note, superseded.** [read] completeness.md:115 says a window coordinate is "(w mod b) − b/2 from a 32-bit word"; at b = 256 that gives [−128, 127], not the [−136, 119] in the same sentence, and it is not E0's byte sampler. The final documents do not use it.

## What was built

- `rust/`: standalone crate `offset-oracle`, zero dependencies, with its own Keccak-f[1600], SHA3-256 and SHAKE256 (`src/keccak.rs`), the derivation (`src/lib.rs`), a vector printer (`src/main.rs`) and 11 property tests (`tests/properties.rs`).
- `python/offset_ref.py` (hashlib reference written from the E0 text), `python/gen_vectors.py`, `python/props.py`, `props.log` (41 PASS, 0 FAIL).
- `vectors/vectors.rust.txt` and `vectors/vectors.python.txt`: 167 lines each, byte-identical (sha256 70ed709c…69cac1). [run]

Vector content: both tags; a 17-value digest chain over message lengths 0, 1, 7, 8, 9, 32, 63, 64, 65, 71, 72, 135, 136, 137, 272, 4096; 48 stream samples (head, and bytes 131,040 to 131,071), including level, object, group and chunk at 2^32 − 1; the four response sites at E1 lengths under two keys; lengths 0, 1, 4095, 4096, 4097; all 25 Z_q sites of the E1 table (619,520 elements); 10 hand-made word sequences hitting every sampler branch; three toy moduli.

- **A real rejection at q.** [run] The 619,520 table elements contain no rejected word, so the vectors add the first chunk of site (level 0, e, group 0) that has one: chunk 4825, element 3570, word 4,294,967,244, 4,097 words for 4,096 elements. The two implementations find it by different methods and agree.
- **The fallback** (2^−203) is unreachable by hashing at q. It is covered by hand-made words (all 2^32 − 1 gives 98) and by toy moduli through the real hash path (q = 2^31 − 1: 10 fallbacks in 5,000).
- **Third opinion.** [run] `props.py` part 5 loads the eight derivation functions out of `soundness-final/final_checks.py`: same digest chain, same window offsets at all four levels, same Z_q offsets on 487,424 elements. The documents' script, the Python reference and the Rust crate are one function.

## Properties the proofs use

| Property | Result | Label |
|---|---|---|
| Law of one capped draw, ρ = 99/2^32 | Pr[x] = (1 − ρ^8)/q for x ≥ 99; (1 − ρ^8)/q + ρ^8/99 for x < 99. The fallback word w gives w − q, one word per value of [0, 98] | [exact] |
| Total variation from uniform | exactly ρ^8·(q − 99)/q = 2^−202.965147073; ρ^8 = 2^−202.965147039 | [exact] |
| Soundness E0 "(99/2^32)^8 = 2^−202.97" | correct as an upper bound | [exact] |
| Completeness 1.4 "< 2^−202.965" | correct, margin 1.5·10^−4 bits | [exact] |
| ε_samp = D·ρ^8 = 2^−176.515 | 2^−176.515476; bounds Pr[some fallback] by Bernoulli, slack below 2^−354; the right quantity for Lemma 1.1's coupling | [exact] |
| D = 91,652,480 = 262,528 + 256·356,992; 619,520 per verification | arithmetic confirmed from the E1 table | [exact] |
| Pointwise bias | the 99 low residues have relative excess 2^−177.59; the rest a deficit 2^−202.97 | [exact] |
| Closed form vs brute force | equal on 6 scaled-down parameter sets over all word tuples, both languages (includes cap 8) | [exact] |
| Consecutive elements of one chunk independent | joint count = product on 3 parameter sets, all tuples | [exact] |
| Total function | value in Z_q after 1 to 8 words for every input; 2,000,000 (Rust) and 180,000 (Python) random and adversarial inputs | [exact] by structure, [run] |
| Window bytes exactly uniform | W_2 from 1 byte value each, W_3 from 8, W_4 = W_5 from 4 | [exact] |
| Low digits of y = z + o | L2: the two low base-16 digits take each of 256 values once; L3 low base-32 digit 8 times each; L4, L5 low base-64 digit 4 times each. Checked for z in [−5000, 5000], which covers every residue, so it holds for all z | [exact] |
| Low field digit of x + u mod q | not exactly uniform even for uniform u (q is not a multiple of b): TV = r(b − r)/(bq), r = q mod b: 2^−31.09 (b = 8), 2^−30.72 (16), 2^−30.56 (32), 2^−28.01 (64). The documents do not claim uniformity here; they use exact digit laws (`budget.field_stats`) | [exact], [read] |
| H_off addresses | every input is 84 bytes, so none is a proper prefix of another; injective in (d, level, object, group, chunk), 30,000 addresses | [exact] |
| H_dig step inputs | pairwise prefix-free | [exact] |
| H_dig vs H_off | T_DIG and T_OFF first differ at byte 17, so no input of one is prefix-comparable with one of the other, before any padding argument. SHA3-256 and SHAKE256 share rate 136 and differ only in the suffix (06 vs 1F) | [exact] |
| Length independence | the first n offsets of a site do not depend on the requested length | [run] |

Lean note: `offsets b` in OffsetDigits.lean is [−b/2, b/2); W_2 = [−136, 119] is not that set at b = 256. completeness.md Lemma 6.2 bridges it by a shift of 8. My L2 check is direct and does not use that bridge. [exact]

## Open byte-level choices, with closing text

The vectors fix each as written. O1 (second option), O2, O3, O6 and O8 change the bytes if decided otherwise.

- **O1, creation input prefixes every step input.** [exact] Either add to E0: "The input set of H_dig is not prefix-free: T_DIG prefixes every step input. No step uses prefix-freeness; the two kinds differ in length (32 against at least 72 bytes)." Or change creation to "d := SHA3-256(T_DIG0), T_DIG0 := protocol_tag("akita-pcs/offset-digest-init/v9")" (31 bytes, differs from T_DIG at byte 23). The second changes every vector.
- **O2, what one absorb is.** [read]+[run] "A digest step is made once per call of the sponge's `absorb` with a non-empty input, and m is that call's whole input. This includes the absorbs spongefish makes when the transcript is created (session identifier, instance). Prover and verifier MUST make the same calls with the same boundaries."
- **O3, empty absorb.** [read] Literal E0 steps d with LE64(0); `FoldWork::commit` makes an empty absorb on the live sponge (`proof_stream.rs:941-949`) and empty messages are otherwise skipped (`proof_stream.rs:470-475`, `channel.rs:80-84`). Text: "An absorb with empty input does not change d."
- **O4, "word-aligned".** [read] `WORD_BYTES = 8` (`proof_stream.rs:87, 446-450`). Text: "m is the absorbed form: the wire bytes zero-padded to a multiple of 8 bytes. |m| is the byte length after padding."
- **O5, stream and chunk length.** "X_{s,j} is the SHAKE256 output read from its first byte. Chunk j serves coordinates 4096j to 4096j + 4095. A window chunk reads at most 4,096 bytes and a Z_q chunk at most 131,072. Unread output is discarded; the last chunk may be short."
- **O6, word use across elements (sequential vs fixed 8-word slots).** [run] They differ after the first rejected word. Both existing scripts are sequential. Text: "Word t of a chunk is bytes 4t to 4t + 3, little-endian. Element 0 of a chunk starts at word 0. Each later element starts at the word after the last word its predecessor read, which after a fallback is the ninth."
- **O7, output representation.** "A Z_q offset is the integer in [0, q). A response offset is a signed integer. 'b mod 32' and 'b mod 64' are the low 5 and 6 bits of the byte."
- **O8, level field of the T objects.** [read] `final_checks.py` uses level 5 with key F_4. Text: "ℓ_s carries the level of the object: h for u_t, u_F1, u_F2 of C_{W,h} (key F_{h−1}), h for u_e, u_H1, u_H2 (key E_h), h for o^(h) (key F_h)."
- **O9, group field.** [guess] beyond one group. Text: "group is the zero-based index of the commitment group in schedule order. At C1 it is 0 at every site."
- **O10, linear index i of a coordinate. Not closed.** [read] R3 names orders ("(g, c, i, t, u) of (100)", "A-image order", "slice and row", "response coefficient") but gives no formula, no most-significant index and no coefficient order inside a ring element. One formula per site kind is needed, e.g. "i = (((g·C + c)·I + i′)·T + t)·U + u, last index fastest; ring coefficients in ascending degree" (that example is a [guess]). The vectors index 0 to n − 1 and do not cover this.
- **O11, domain of the address.** "level, object, group and j are below 2^32. Only the sites of the E1 table exist. Object 1 is read only by the window sampler and only at levels 2 to 5; objects 2 to 7 only by the Z_q sampler." The tag alone does not prevent two samplers reading one stream.
- **O12, hash functions.** "H_dig is SHA3-256 and H_off is SHAKE256 of FIPS 202." Tag names contain no NUL byte (`codec.rs:25-33` warns that trailing NULs collide).

The tag does not bind q, the window, the sampler or the site length; they are bound only through the schedule digest inside d (R4, R10). That is sufficient. [read]

## Not checked

- The canonical coordinate orders of R3 (O10) against the Akita code.
- Whether P_256 derives T_{h+1} offsets for the kept attempt only, which D assumes; I confirmed D's arithmetic, not the prover behaviour.
- N_d, ε_coll, and the independence of the three Keccak functions (G4).
- The side digest inside a real transcript: F′ is not implemented, so the vectors use synthetic messages.
- The Lean file was not rebuilt.

## Commands (from `offset/swarm/s03-oracle-vectors/`), all exit 0

- `python3 -I -c "import sys; sys.path.insert(0,'python'); import runpy; runpy.run_path('python/gen_vectors.py', run_name='x')" > vectors/vectors.python.txt`
- `cd rust && CARGO_TARGET_DIR=/tmp/akita-swarm/s03-oracle-vectors/target cargo build --release --offline`
- `/tmp/akita-swarm/s03-oracle-vectors/target/release/offset-oracle > vectors/vectors.rust.txt`
- `cmp vectors/vectors.rust.txt vectors/vectors.python.txt`
- `cd rust && CARGO_TARGET_DIR=… cargo test --release --offline` (11 passed)
- `cd rust && CARGO_TARGET_DIR=… cargo clippy --release --offline --all-targets -- -D warnings`
- `python3 -I python/props.py ../../soundness-final/final_checks.py > props.log` (41 PASS, about 6 s)

One earlier `props.py` run was stopped by me (it computed (1 − ρ^8)^D as an exact fraction and did not finish); that line is now the Bernoulli bound. Cargo 1.99.1, Python 3.15.2, macOS.

Files, all under `/Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/swarm/s03-oracle-vectors/`:
- `rust/Cargo.toml`, `rust/src/keccak.rs`, `rust/src/lib.rs`, `rust/src/main.rs`, `rust/tests/properties.rs`
- `python/offset_ref.py`, `python/gen_vectors.py`, `python/props.py`
- `props.log`
- `vectors/vectors.rust.txt`, `vectors/vectors.python.txt`
