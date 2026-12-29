#[path = "support/workspace_schedules.rs"]
mod workspace_schedules;
use workspace_schedules::load_workspace_scheme;

use akita_config::proof_optimized::fp32;
use akita_cpu_backend::{CpuBackend, DensePoly, GroupContext};
use akita_params::BasisMode;
use akita_prover::SelectedProverOpeningData;
use akita_types::{GroupBatchStatement, OpeningClaims, PolynomialGroupClaims};
use jolt_field::{CanonicalEncoding, ExtField};
use std::sync::Arc;
use std::time::Instant;

type Config = fp32::Dense;
type F = fp32::Field;
type E = fp32::ExtensionField;

const DOMAIN: &[u8] = b"fprime-e2e";
const MODULUS: u64 = 4_294_967_197;

struct SplitMix(u64);

impl SplitMix {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
}

fn dig64(bits: u64) -> u64 {
    let mut magnitude = 0u64;
    for digit in 0..5 {
        if (bits >> digit) & 1 == 1 {
            magnitude += 64 << (7 * digit);
        }
    }
    (MODULUS - magnitude % MODULUS) % MODULUS
}

fn env_or<T: std::str::FromStr>(name: &str, default: T) -> T {
    std::env::var(name)
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(default)
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let nv: usize = env_or("FPRIME_NUM_VARS", 30);
    let seed: u64 = env_or("FPRIME_SEED", 1);
    let input = std::env::var("FPRIME_INPUT").unwrap_or_else(|_| "random".into());
    let mut rng = SplitMix(seed);
    let evaluations: Vec<F> = (0..(1usize << nv))
        .map(|_| {
            let value = match input.as_str() {
                "random" => rng.next() % MODULUS,
                "zero" => 0,
                "dig64" => dig64(rng.next()),
                other => panic!("unknown FPRIME_INPUT {other}"),
            };
            F::from_u128_reduced(u128::from(value))
        })
        .collect();
    let base_point: Vec<F> = (0..nv)
        .map(|_| F::from_u128_reduced(u128::from(rng.next() % MODULUS)))
        .collect();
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
    let started = Instant::now();
    let proved = scheme.batched_prove(&setup, prover_data, &backend, DOMAIN, BasisMode::Lagrange);
    let proof = proved?;
    let verifier = scheme.verifier(scheme.setup_verifier(&setup)?)?;
    let verify = |bytes: &[u8]| {
        let claims = OpeningClaims::from_groups(vec![PolynomialGroupClaims::new(
            point.clone(),
            vec![evaluation],
            &commit_output.committed_group,
        )?])?;
        let statement = GroupBatchStatement::new(selection, claims)?;
        verifier.batched_verify(
            bytes,
            DOMAIN,
            statement,
            BasisMode::Lagrange,
            akita_verifier::SetupPolicy::Check(None),
        )
    };
    verify(&proof)?;
    let folder = std::path::PathBuf::from(std::env::var("RUN_FOLDER")?);
    std::fs::write(folder.join("proof"), &proof)?;
    let mut commitment = Vec::new();
    akita_serialization::AkitaSerialize::serialize_uncompressed(
        &commit_output.committed_group,
        &mut commitment,
    )?;
    std::fs::write(folder.join("commitment"), &commitment)?;
    println!(
        "verified=true input={input} seed={seed} nv={nv} version={} bytes={} elapsed_ms={} root_prefix={:02x}{:02x}",
        akita_transcript::PROTOCOL_VERSION,
        proof.len(),
        started.elapsed().as_millis(),
        proof[256],
        proof[257],
    );
    Ok(())
}
