# Single-word paired honest prover measurements

Stock checkout 999b59f0b4ba5caa8790d48cb2fd8d14a5e99719. Only the private archive has measurement changes. The schedule is fp32_dense, 30 variables, 1 polynomial, no precommitments, nonchunked, Lagrange evaluations, direct setup. The stock random-table opening verified with 70,788 bytes. The instrumented native control produced the identical commitment and proof.

## Quick replay

Use Python 3 with replay.py and summary.csv in the same directory. This verifies the reported signed differences against both energies and recomputes threshold counts, root-mean-square changes and the empirical proxy. This small replay uses recorded statistics. It does not rerun Akita.

    python3 -B replay.py

The full replay needs the pinned checkout and all dependencies in the offline cargo cache. Copy the scripts from the parent directory. A macOS build used Rust 1.99.1, four build jobs, four Rayon threads, and /usr/bin/time -l. Run one test at a time. The nearest completed run uses about 8.6 GB peak RSS. In a new empty work directory copy pin, env, *.py, *.sh and *.rs. Optional AKITA_SOURCE points at a checkout with the pinned commit. To reproduce the exact random setup draws, also copy samples/ with the 24 base.u32 files, parameters.json files and 12 seeds files. Otherwise fresh samples are drawn.

    cp -R paired /absolute/path/to/new-directory
    cd /absolute/path/to/new-directory
    bash reproduce.sh

The stock build first runs the original driver.rs without any library changes. instrument.py edits an isolated archive. The fixture driver uses the same prover algorithm but discards simulated output before verification or persistence. Native mode verifies under its own supplied setup, including the modified setup when specified. The simulated setups do not match the stock fixed setup descriptor and are never represented as outputs of stock setup generation. No verifier checks were edited.

## Random coordinates

The stock geometry is in artifacts/schedule-catalog.tsv and artifacts/schedules/fp32_dense.aks. The row's setup_fields is 5,242,880 and the actual canonical dump is 20,971,520 bytes. The 8,388,608 first_direct_setup_capacity column is not the size of this expanded setup. In stock crates/akita-types/src/proof/setup.rs:222–254 the seed is deterministic and matrix pages are expanded in order. The alternate and sampled setups use the same page intervention for full generation and range reads, via crates/akita-types/src/proof/setup/range.rs:30. No setup cache feature was used.

The pinned pairs use one fresh-looking deterministic field sample on indices 0, 219783, 1729007 and 5242879. All other words are unchanged. A separate no-change repeat calibrates determinism. The original seed controls are examples, with no sampling inference across positions. Input classes use driver.rs seed 1. The random table is SplitMix words modulo q. The structured dig64 table uses five independently addressed low bits selecting contributions −64·128^k for k=0,…,4, then reduces the sum modulo q. This does not require that its canonical decomposition retain all five selected digits. Each opening point is generated from the same stream after constructing its input table.

For samples 00–23, iid.py uses os.urandom for 5,242,880 little-endian 32-bit integers, redrawing words ≥ 4,294,967,197 by secrets.randbelow(q). It independently draws a position uniformly among the 5,242,880 and a uniform replacement, retaining an equal redraw if one occurs. Both runs must dump the exact requested matrix. The setup distribution claim is conditional on OS random outputs modeled as independent uniforms. All sampled pairs use the same random input, seed 1.

In simulation, before each ordinary PoW plus field draw and before each fold search, the prover takes the sponge of a new synthetic standalone channel. Its session label is the UTF-8 encoding of Rust format!("measurement/v1/{tape}/{run_index}/{run_offset}/{site:?}"). It depends on grinding-plan coordinates, never accepted nonce history or setup. The 505 used (run_index,run_offset) pairs are distinct, and offsets are all zero for this schedule. Samples 00–11 and pinned simulated pairs use tape 1. For 12–23, tape fresh, append the 32-byte OS-random seed at run_index from a 517-entry table drawn independently per pair. The two sides of each pair use the same table.

Existing candidate generation, finite PoW searches, sparse challenge decoders, admissions, live replay, recovery of a selected response, and terminal encoding are unchanged. The original first_jointly_accepted_nonce scans independently in each run. A change to the accepted index therefore changes the selected mask but does not change the coins of the following stage. The new channels use actual deterministic Keccak/Spongefish and Jolt code, including codec rejection. Independent random slot seeds provide independent pseudorandom starting points under this fixture. This does not prove ideal uniform output bytes, independent nonce responses, or independence conditional on successful grinding. The fixed-tape diagnostic requires no distribution assumption for those frozen values.

Key stock locations are crates/akita-types/src/transcript_grinding/replay.rs:212–218,254–260,408–451, crates/akita-prover/src/protocol/fold_grind.rs:99–141,191–205,230–306 and crates/akita-transcript/src/proof_stream.rs:960–1029.

## Checks and metric

The source is the physical signed-byte vector passed to the recursive fold, witness.committed when present. It is dumped before admission at nonce zero. The five measured lengths are 3,908,608, 755,712, 252,416, 114,688 and 81,152 for S2 through T. Zero padding does not affect the total. Response z is the centered i32 vector immediately before the stock admission check. See crates/akita-cpu-backend/src/opaque/recursive/witness/recursive_kernels.rs:34–41,67–74 and crates/akita-cpu-backend/src/opaque/fold.rs:728–759,764–804. delta.rs uses checked integer arithmetic. Energy is the sum of squares, delta is replacement minus original and l2diff_sq is the squared length of the difference vector.

audit.py checks all other setup words byte-for-byte, distinct plan positions, matched start fingerprints and PoW nonce records, every common preview and mask, sequential attempts, and identical root responses under fixed coins. For fresh setups it also checks 498 complete raw field draw buffers and every common raw fold message byte-for-byte. For every fresh-setup attempt, even one observed only on one side, the pre-preview channel's fingerprint is compared against a fresh instantiation of its own slot. We do not probe unused nonces or estimate the number of passing candidates past the first. Pinned data were initially taken with start and post-PoW fingerprints and decoded masks, before adding full raw draw logging to the fresh-setup build. A dash in controls.csv denotes absent raw logging, not a matching digest. The native modes use no synthetic channel and exhibit transcript divergence when their setup change affects the transcript.

pairs.csv and deltas.csv contain full per-pair controls and changes. The pinned- prefixed versions include just the original calibration series. attempts.csv has one row per actual probe, controls.csv one row per execution, summary.csv one row per fresh setup pair. See diagnostic.md for the fixed cohort test and its limitations.
