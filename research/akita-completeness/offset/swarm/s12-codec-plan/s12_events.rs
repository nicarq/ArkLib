#![allow(missing_docs)]

#[path = "support/workspace_schedules.rs"]
mod workspace_schedules;
use workspace_schedules::load_workspace_scheme;

use akita_config::proof_optimized::fp32;
use akita_cpu_backend::{CpuBackend, DensePoly, GroupContext};
use akita_params::BasisMode;
use akita_prover::SelectedProverOpeningData;
use akita_transcript::{ProtocolMessageKind, TranscriptEvent};
use akita_types::{GroupBatchStatement, OpeningClaims, PolynomialGroupClaims};
use jolt_field::{CanonicalEncoding, ExtField};
use std::sync::Arc;

type Config = fp32::Dense;
type F = fp32::Field;
type E = fp32::ExtensionField;

const DOMAIN: &[u8] = b"s12-events";

fn kind_name(kind: u32) -> &'static str {
    match kind {
        k if k == ProtocolMessageKind::PublicValue as u32 => "PublicValue",
        k if k == ProtocolMessageKind::ProofLength as u32 => "ProofLength",
        k if k == ProtocolMessageKind::ProofAtoms as u32 => "ProofAtoms",
        k if k == ProtocolMessageKind::Challenge as u32 => "Challenge",
        k if k == ProtocolMessageKind::GrindingNonce as u32 => "GrindingNonce",
        k if k == ProtocolMessageKind::GrindingCheck as u32 => "GrindingCheck",
        k if k == ProtocolMessageKind::FoldResponseNonce as u32 => "FoldResponseNonce",
        _ => "Other",
    }
}

fn word(site: &[u8; 32], index: usize) -> u32 {
    u32::from_le_bytes(site[4 * index..4 * index + 4].try_into().unwrap())
}

fn dump(label: &str, events: &[TranscriptEvent], verbose_prefix: usize) {
    let mut first_fold_response = None;
    let mut counts = std::collections::BTreeMap::<&str, usize>::new();
    for (index, event) in events.iter().enumerate() {
        let TranscriptEvent::Context(record) = event;
        *counts.entry(kind_name(record.kind)).or_default() += 1;
        if first_fold_response.is_none()
            && record.kind == ProtocolMessageKind::FoldResponseNonce as u32
        {
            first_fold_response = Some(index);
        }
    }
    let cut = first_fold_response.unwrap_or(events.len());
    let challenges_before = events[..cut]
        .iter()
        .filter(|TranscriptEvent::Context(r)| r.kind == ProtocolMessageKind::Challenge as u32)
        .count();
    let pow_before = events[..cut]
        .iter()
        .filter(|TranscriptEvent::Context(r)| r.kind == ProtocolMessageKind::GrindingNonce as u32)
        .count();
    println!("[{label}] events_total={} counts={counts:?}", events.len());
    println!("[{label}] first_FoldResponseNonce_index={first_fold_response:?}");
    println!("[{label}] Challenge_records_before_first_FoldResponseNonce={challenges_before}");
    println!("[{label}] GrindingNonce_records_before_first_FoldResponseNonce={pow_before}");
    let _ = verbose_prefix;
    for (index, event) in events.iter().enumerate() {
        let TranscriptEvent::Context(r) = event;
        println!(
            "[{label}] {index}\t{}\tfamily={}\tinvocation={}\tlevel={}\tstage={}\tround={}\tgroup={}\tdetail={}\tatoms={}\tbytes={}\tchallenge_bytes={}",
            kind_name(r.kind),
            word(&r.site_id, 0),
            word(&r.site_id, 1),
            word(&r.site_id, 2),
            word(&r.site_id, 3),
            word(&r.site_id, 4),
            word(&r.site_id, 5),
            word(&r.site_id, 7),
            r.atom_count,
            r.encoded_bytes,
            r.challenge_bytes
        );
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    if std::env::var_os("S12_CODEC_TABLE").is_some() {
        use akita_transcript::ChallengeCodec;
        let mut len = 1usize;
        while len <= (1usize << 23) {
            println!("codec\t{len}\t{:?}", <E as ChallengeCodec>::challenge_bytes(len));
            len = if len < 4200 { len + 1 } else { len + len / 3 };
        }
        for len in [1048560usize, 1048570, 1048575, 1048576, 1048577, 2097152, 4194303, 4194304] {
            println!("codec\t{len}\t{:?}", <E as ChallengeCodec>::challenge_bytes(len));
        }
        return Ok(());
    }

    let nv: usize = std::env::var("K5_NUM_VARS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(30);
    let evaluations: Vec<F> = (0..(1usize << nv))
        .map(|index| F::from_u128_reduced((index as u128).wrapping_mul(2_654_435_761) % 4_294_967_197))
        .collect();
    let base_point: Vec<F> = (0..nv).map(|i| F::from_u128_reduced(i as u128 + 2)).collect();
    let mut layer = evaluations.clone();
    let mut active = layer.len();
    for &x in &base_point {
        let half = active / 2;
        for i in 0..half {
            let lo = layer[2 * i];
            let hi = layer[2 * i + 1];
            layer[i] = lo + (hi - lo) * x;
        }
        active = half;
    }
    let evaluation = E::lift_base(layer[0]);
    drop(layer);
    let point: Vec<E> = base_point.iter().map(|&x| E::lift_base(x)).collect();
    let polynomial = DensePoly::from_field_evals(nv, &evaluations)?;
    drop(evaluations);

    let scheme =
        load_workspace_scheme::<Config>(akita_params::ChunkedWitnessCfg::default_non_chunked())?;
    let setup = scheme.setup_prover(nv, 1)?;
    let backend = Arc::new(CpuBackend::new(setup.expanded.clone())?);
    let source = backend.import_source(vec![polynomial])?;
    let commit_output = backend.commit(
        scheme.schedules(),
        &source,
        GroupContext::scheduler_without_precommitted_groups(),
    )?;
    let prover_claims = OpeningClaims::from_groups(vec![PolynomialGroupClaims::new(
        point.clone(),
        vec![evaluation],
        commit_output.committed_group.clone(),
    )?])?;
    let prover_data = SelectedProverOpeningData::from_committed_claims::<Config>(
        prover_claims,
        vec![commit_output.private_handle.clone()],
        scheme.schedules(),
    )?;
    let selection = prover_data.selection();

    akita_transcript::clear_thread_events();
    let proof = scheme.batched_prove(&setup, prover_data, &backend, DOMAIN, BasisMode::Lagrange)?;
    let prover_events = akita_transcript::thread_events();
    println!("num_vars={nv} proof_len_bytes={}", proof.len());
    dump("prover", &prover_events, 4);

    let verifier = scheme.verifier(scheme.setup_verifier(&setup)?)?;
    let verifier_claims = OpeningClaims::from_groups(vec![PolynomialGroupClaims::new(
        point,
        vec![evaluation],
        &commit_output.committed_group,
    )?])?;
    let statement = GroupBatchStatement::new(selection, verifier_claims)?;
    akita_transcript::clear_thread_events();
    verifier.batched_verify(
        &proof,
        DOMAIN,
        statement,
        BasisMode::Lagrange,
        akita_verifier::SetupPolicy::Check(None),
    )?;
    let verifier_events = akita_transcript::thread_events();
    dump("verifier", &verifier_events, 4);
    let same = prover_events == verifier_events;
    println!("prover_and_verifier_event_streams_equal={same}");
    println!("verified=true");
    Ok(())
}
