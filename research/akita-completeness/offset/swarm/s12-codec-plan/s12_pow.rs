#![allow(missing_docs)]
//! s12-codec-plan: proof-of-work rule of K3, checked against an independent
//! evaluation of the predicate through the prover's public sponge oracle.

use akita_transcript::{
    new_prover_channel, new_verifier_channel, ProverTranscript, VerifierTranscript,
};

fn leb128(mut value: u64) -> Vec<u8> {
    let mut out = Vec::new();
    loop {
        if value < 0x80 {
            out.push(value as u8);
            return out;
        }
        out.push((value as u8) | 0x80);
        value >>= 7;
    }
}

fn unleb128(bytes: &[u8]) -> u64 {
    bytes
        .iter()
        .enumerate()
        .map(|(i, b)| u64::from(b & 0x7f) << (7 * i))
        .sum()
}

fn verifier_accepts(session: &[u8], bits: u32, narg: &[u8]) -> bool {
    let mut verifier = new_verifier_channel(session, narg);
    let checked = verifier.check_grind(bits).is_ok();
    checked && verifier.check_eof().is_ok()
}

fn main() {
    let mut all_ok = true;
    for bits in 1u32..=12 {
        for trial in 0u32..8 {
            let session = format!("s12-pow-{bits}-{trial}");
            let session = session.as_bytes();
            let live = new_prover_channel(session);
            let oracle = live.verifier_message_oracle();
            let passes = |counter: u64| {
                let mut check = [0u8; 8];
                oracle(&counter.to_le_bytes(), &mut check);
                u64::from_le_bytes(check) & ((1u64 << bits) - 1) == 0
            };
            let limit = 1u64 << (bits + 7);
            let in_range: Vec<u64> = (0..limit).filter(|&c| passes(c)).collect();
            let first_over = (limit..).find(|&c| passes(c)).unwrap();

            let mut prover = new_prover_channel(session);
            let ground = prover.grind(bits).is_ok();
            let sent = unleb128(prover.narg_string());
            let least_ok = ground && in_range.first() == Some(&sent);
            let canonical = prover.narg_string() == leb128(sent).as_slice();
            let accepts_least = verifier_accepts(session, bits, &leb128(sent));
            let later: Vec<u64> = in_range.iter().copied().filter(|&c| c > sent).collect();
            let accepts_all_later = later
                .iter()
                .all(|&c| verifier_accepts(session, bits, &leb128(c)));
            let rejects_failing = (0..limit.min(4096))
                .filter(|&c| !passes(c))
                .all(|c| !verifier_accepts(session, bits, &leb128(c)));
            let rejects_over = !verifier_accepts(session, bits, &leb128(first_over));
            let ok = least_ok
                && canonical
                && accepts_least
                && accepts_all_later
                && rejects_failing
                && rejects_over
                && !later.is_empty();
            all_ok &= ok;
            println!(
                "g={bits}\ttrial={trial}\tcounters=2^{}\tpassing_in_range={}\texpected={}\tprover_sent={sent}\tleast_passing={:?}\tprover_takes_least={least_ok}\tverifier_accepts_least={accepts_least}\tnon_minimal_passing={}\tverifier_accepts_all_non_minimal={accepts_all_later}\tverifier_rejects_failing_counters={rejects_failing}\tfirst_passing_counter_at_or_above_2^(g+7)={first_over}\tverifier_rejects_it={rejects_over}\tok={ok}",
                bits + 7,
                in_range.len(),
                limit >> bits,
                in_range.first(),
                later.len(),
            );
        }
    }
    println!("all_ok={all_ok}");
    std::process::exit(i32::from(!all_ok));
}
