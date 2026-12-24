#!/usr/bin/env python3
"""Insert a counter in front of every prover-side transcript absorb or construction site of an Akita worktree.

Usage: python3 -I instrument.py /tmp/akita-swarm/s13-code-facts

Run it once on a clean checkout of 999b59f0. It refuses a file whose site line is not the expected text. The
counters are read by the example k5_events_all (built from referee-fixes/k5_events.rs by the same script).
"""
import sys
from pathlib import Path

SITES = [
    ("crates/akita-transcript/src/proof_stream.rs", 240, "ProverState::new(&standalone_session_id()", "live_channel_new"),
    ("crates/akita-transcript/src/proof_stream.rs", 474, "state.prover_message_with(wire, word_padded", "send_padded"),
    ("crates/akita-transcript/src/proof_stream.rs", 609, "state.prover_message_with(", "length_word"),
    ("crates/akita-transcript/src/proof_stream.rs", 945, "state.prover_message_with(", "commit_empty"),
    ("crates/akita-transcript/src/proof_stream.rs", 965, "let mut detached =", "preview_new_with_seed"),
    ("crates/akita-transcript/src/proof_stream.rs", 969, "state.public_message_as(&NonceAtom::new(nonce)", "preview_nonce_word"),
    ("crates/akita-transcript/src/proof_stream.rs", 992, "jolt_transcript::ProverTranscript::grind(&mut self.state, bits)", "preview_grind"),
    ("crates/akita-transcript/src/proof_stream/channel.rs", 82, "self.public_message_as(bytes, word_padded);", "public_nonempty"),
    ("crates/akita-transcript/src/proof_stream/nonce.rs", 73, "state.prover_message_with(", "send_nonce"),
    ("crates/akita-types/src/transcript_grinding/replay.rs", 315, "state.grind(bits).map_err(", "live_grind"),
]

PROBE = '''
/// Counters of prover-side transcript absorb and construction sites (measurement only, not part of Akita).
pub mod absorb_probe {
    use std::sync::atomic::{AtomicU64, Ordering};

    /// Site names, in counter order.
    pub const NAMES: [&str; %d] = [%s];
    static COUNTS: [AtomicU64; %d] = [const { AtomicU64::new(0) }; %d];

    /// Count one execution of site `index`.
    pub fn hit(index: usize) {
        COUNTS[index].fetch_add(1, Ordering::Relaxed);
    }

    /// Zero every counter.
    pub fn reset() {
        for count in &COUNTS {
            count.store(0, Ordering::Relaxed);
        }
    }

    /// Current counts with their names.
    pub fn snapshot() -> Vec<(&'static str, u64)> {
        NAMES.iter().zip(&COUNTS).map(|(name, count)| (*name, count.load(Ordering::Relaxed))).collect()
    }
}
'''


def main():
    root = Path(sys.argv[1])
    by_file = {}
    for index, (rel, line, text, name) in enumerate(SITES):
        by_file.setdefault(rel, []).append((line, text, index))
    for rel, sites in by_file.items():
        path = root / rel
        lines = path.read_text().split("\n")
        for line, text, index in sorted(sites, reverse=True):
            current = lines[line - 1]
            if not current.strip().startswith(text):
                sys.exit(f"{rel}:{line} is {current.strip()!r}, expected {text!r}")
            indent = current[:len(current) - len(current.lstrip())]
            prefix = "crate" if "akita-transcript" in rel else "akita_transcript"
            lines.insert(line - 1, f"{indent}{prefix}::absorb_probe::hit({index});")
        path.write_text("\n".join(lines))
    lib = root / "crates/akita-transcript/src/lib.rs"
    n = len(SITES)
    names = ", ".join(f'"{s[3]}"' for s in SITES)
    lib.write_text(lib.read_text() + PROBE % (n, names, n, n))
    example = root / "crates/akita-pcs/examples/k5_events_all.rs"
    source = example.read_text()
    old = "    akita_transcript::clear_thread_events();\n    let proof = scheme.batched_prove("
    assert source.count(old) == 1
    source = source.replace(old, "    akita_transcript::absorb_probe::reset();\n" + old)
    old = '    println!("num_vars={nv} proof_len_bytes={}", proof.len());\n'
    assert source.count(old) == 1
    source = source.replace(old, old + '    for (name, count) in akita_transcript::absorb_probe::snapshot() {\n'
                            '        println!("absorb_probe\\t{name}\\t{count}");\n    }\n')
    example.write_text(source)
    print(f"instrumented {n} sites")


if __name__ == "__main__":
    main()
