use std::env;
use std::fs;
use std::path::PathBuf;

use akita_params::{FoldParams, FoldSchedule, PolynomialGroupLayout, ScheduleLookupKey};
use akita_planner::generated_families::ALL_GENERATED_FAMILIES;
use akita_planner::SelectiveL2ResponseModelId;
use akita_sis_estimator::{estimate_schedule_security, ScheduleSisBound};

fn route_label(route: akita_params::InnerCommitSecurityRoute) -> String {
    match route {
        akita_params::InnerCommitSecurityRoute::Linf(key) => format!("Linf(collision={})", key.coeff_linf_bound),
        akita_params::InnerCommitSecurityRoute::L2 { table_key, response_l2_sq_cap, .. } => format!(
            "L2(cap={},collision_l2sq=2^{:.3})",
            response_l2_sq_cap,
            (table_key.collision_l2_sq as f64).log2()
        ),
    }
}

fn interval(log_basis: u32, digits: usize) -> (i128, i128) {
    let b = 1i128 << log_basis;
    let geo = (b.pow(digits as u32) - 1) / (b - 1);
    (-(b / 2) * geo, (b / 2 - 1) * geo)
}

fn level_line(name: &str, fold: &FoldParams) -> String {
    let p = &fold.params;
    let g = p.final_group();
    let blocks = g.profile.blocks;
    let inner = g.inner_commit_matrix_params();
    let (lo, hi) = interval(g.log_basis_open(), g.num_digits_fold());
    format!(
        "{name}\td_a={}\tblocks={}\tpositions={}\tlive_rings={}\tinner=base2^{}x{}\topen=base2^{}x{}\tfold=base2^{}x{}\tinterval=[{lo},{hi}]\tchal=pm1:{},pm2:{}\tA_rank={}\tA_width={}\tA_route={}\tB_rank={}\tD_rank={}\tslices={:?}\tpayload={:?}\trelation={:?}\tsrc={:?}\tin={}\tout={}",
        p.d_a(),
        blocks.live_blocks,
        blocks.positions_per_block,
        blocks.live_ring_elements_per_claim,
        g.log_basis_inner(),
        g.num_digits_inner(),
        g.log_basis_open(),
        g.num_digits_open(),
        g.log_basis_open(),
        g.num_digits_fold(),
        g.fold_challenge_config().count_pm1,
        g.fold_challenge_config().count_pm2,
        inner.output_rank(),
        inner.input_width(),
        route_label(inner.security_route()),
        g.profile.outer.matrix.output_rank(),
        p.open_matrix.output_rank(),
        g.profile.outer_slice_count,
        p.payload_mode,
        p.ring_relation_mode,
        p.source_encoding,
        fold.input_witness_len,
        fold.output_witness_len,
    )
}

fn describe(label: &str, key: &ScheduleLookupKey, schedule: &FoldSchedule, policy: &akita_planner::PlannerPolicy) {
    println!("== {label}");
    println!("{}", level_line("L0", &schedule.root));
    for (i, fold) in schedule.recursive_folds.iter().enumerate() {
        println!("{}", level_line(&format!("L{}", i + 1), fold));
    }
    let t = &schedule.terminal;
    println!(
        "T\tblocks={}\tpositions={}\tlive_rings={}\tinner=base2^{}x{}\tfold=base2^{}x{}\tchal=pm1:{},pm2:{}\tA_rank={}\tA_width={}\tA_route={}\tl2_cap={:?}\tin={}\tshape={:?}",
        t.blocks.live_blocks,
        t.blocks.positions_per_block,
        t.blocks.live_ring_elements_per_claim,
        t.inner.digits.log_basis,
        t.inner.digits.num_digits,
        t.fold.log_basis,
        t.fold.num_digits,
        t.fold_challenge_config.count_pm1,
        t.fold_challenge_config.count_pm2,
        t.inner.matrix.output_rank(),
        t.inner.matrix.input_width(),
        route_label(t.inner.matrix.security_route()),
        t.response_l2_sq_cap(),
        t.input_witness_len,
        t.response_shape,
    );
    match akita_schedules::expanded_schedule_proof_estimate_bytes(key, schedule, policy) {
        Ok(bytes) => println!("proof_estimate_bytes\t{bytes}"),
        Err(e) => println!("proof_estimate_bytes\terror: {e}"),
    }
    match akita_schedules::expanded_schedule_proof_bound(key, schedule, policy) {
        Ok(bytes) => println!("proof_bound_bytes\t{bytes}"),
        Err(e) => println!("proof_bound_bytes\terror: {e}"),
    }
    match estimate_schedule_security(schedule) {
        Ok(est) => {
            println!("min_security_bits\t{:.3}\t{}", est.minimum_security_bits(), est.minimum().location);
            for inst in est.instances() {
                if format!("{:?}", inst.role) == "Inner" {
                    let bound = match inst.bound {
                        ScheduleSisBound::Linf(b) => format!("linf:{b}"),
                        ScheduleSisBound::L2Squared(b) => format!("l2sq:2^{:.3}", (b as f64).log2()),
                    };
                    println!(
                        "sis\t{}\t{}\trank={}\twidth={}\tbits={:.3}",
                        inst.location,
                        bound,
                        inst.output_rank,
                        inst.input_width,
                        inst.security_bits()
                    );
                }
            }
        }
        Err(e) => println!("security\terror: {e}"),
    }
}

fn l2_bits(rank: usize, width: usize, collision: u128) -> f64 {
    let params = akita_sis_estimator::scalar_sis_from_ring_euclidean(
        akita_sis_estimator::AkitaModulusProfileId::from(akita_params::SisModulusProfileId::Q32Offset99),
        128,
        rank as u32,
        width as u64,
        collision,
    )
    .expect("params");
    let cost = akita_sis_estimator::estimate(&params, &akita_sis_estimator::EstimateConfig::akita_euclidean_table())
        .expect("estimate");
    match cost.rop {
        akita_sis_estimator::CostValue::Finite(v) | akita_sis_estimator::CostValue::ProvenAboveTarget(v) => v.log2,
        akita_sis_estimator::CostValue::Infinity => f64::INFINITY,
    }
}

fn fixed_caps(key: &ScheduleLookupKey, published: &FoldSchedule, policy: &akita_planner::PlannerPolicy) -> Result<(), String> {
    let l2_challenge = akita_challenges::selective_l2_challenge_config(128).ok_or("no l2 challenge")?;
    let threshold = u128::from(
        akita_challenges::selective_l2_operator_norm_rejection(128, &l2_challenge)
            .ok_or("no rejection")?
            .threshold,
    );
    println!("filter_threshold\t{threshold}\tchallenge_l2_sq_max\t{}", l2_challenge.challenge_l2_sq_max());
    let base_bytes = akita_schedules::expanded_schedule_proof_estimate_bytes(key, published, policy).map_err(|e| e.to_string())?;
    println!("stage\tfactor\tcap\tcollision_exact_log2\ttable_log2\tmin_rank\tpublished_rank\tbits_at_published_rank\tbits_at_min_rank\tbytes_if_same_rank\tdelta_bytes");
    for stage in ["L4", "L5", "T"] {
        let matrix = match stage {
            "L4" => *published.recursive_folds[3].params.final_group().inner_commit_matrix_params(),
            "L5" => *published.recursive_folds[4].params.final_group().inner_commit_matrix_params(),
            _ => published.terminal.inner.matrix,
        };
        let akita_params::InnerCommitSecurityRoute::L2 { response_l2_sq_cap, norm_proof_shape, .. } = matrix.security_route() else {
            return Err(format!("{stage} is not L2"));
        };
        let width = matrix.input_width();
        let rank = matrix.output_rank();
        for factor in [1.0f64, 1.01, 1.02, 1.05, 1.1, 1.2, 1.25, 1.5, 2.0, 3.0, 4.0, 8.0] {
            let cap = (response_l2_sq_cap as f64 * factor).ceil() as u128;
            let collision = akita_params::sis::role_a_collision_l2_sq_for_response_bound(threshold, cap).ok_or("collision")?;
            let Some(table) = akita_params::sis::sis_l2_table_key_for_collision_sq(
                policy.sis_security_policy,
                policy.sis_l2_table_digest,
                policy.sis_modulus_profile,
                128,
                collision,
            ) else {
                println!("{stage}\t{factor}\t{cap}\t{:.3}\tno-table", (collision as f64).log2());
                continue;
            };
            let min_rank = akita_params::sis::min_secure_l2_rank(table, width as u64).unwrap_or(0);
            let bits_pub = l2_bits(rank, width, table.collision_l2_sq);
            let bits_min = if min_rank > 0 { l2_bits(min_rank, width, table.collision_l2_sq) } else { f64::NAN };
            let mut bytes = String::from("rank-change");
            let mut delta = String::from("-");
            if min_rank <= rank {
                let new_matrix = akita_params::InnerCommitMatrixParams::try_new_l2_with_min_rank(table, width, cap, norm_proof_shape)
                    .map_err(|e| e.to_string())?;
                let mut patched = published.clone();
                if stage == "T" {
                    patched.terminal.inner.matrix = new_matrix;
                }
                if new_matrix.output_rank() == rank {
                    match akita_schedules::expanded_schedule_proof_estimate_bytes(key, &patched, policy) {
                        Ok(b) => {
                            bytes = b.to_string();
                            delta = (b as i64 - base_bytes as i64).to_string();
                        }
                        Err(e) => bytes = format!("err:{e}"),
                    }
                }
            }
            println!(
                "{stage}\t{factor}\t{cap}\t{:.3}\t{:.3}\t{min_rank}\t{rank}\t{bits_pub:.3}\t{bits_min:.3}\t{bytes}\t{delta}",
                (collision as f64).log2(),
                (table.collision_l2_sq as f64).log2()
            );
        }
    }
    Ok(())
}

fn main() -> Result<(), String> {
    let args: Vec<String> = env::args().skip(1).collect();
    let mode = args.first().map(String::as_str).unwrap_or("published");
    let family = ALL_GENERATED_FAMILIES
        .iter()
        .find(|f| f.family_name() == "fp32_dense")
        .ok_or("no fp32_dense family")?;
    let mut policy = (family.policy)();
    let key = ScheduleLookupKey::single(PolynomialGroupLayout::singleton(30));
    match mode {
        "published" => {
            let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../artifacts/schedules/fp32_dense.aks");
            let bytes = fs::read(&path).map_err(|e| e.to_string())?;
            let catalog = akita_schedules::ValidatedScheduleCatalog::from_artifact_bytes(
                &bytes,
                family.family_name(),
                &policy,
                family.ring_challenge_config,
            )
            .map_err(|e| e.to_string())?;
            let row = catalog
                .rows()
                .find(|r| r.profiles().final_group.group == PolynomialGroupLayout::singleton(30) && r.profiles().precommitteds.is_empty())
                .ok_or("row 30x1 missing")?;
            describe("published fp32_dense 30x1", &key, row.schedule(), &policy);
        }
        "fixed" => {
            let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../artifacts/schedules/fp32_dense.aks");
            let bytes = fs::read(&path).map_err(|e| e.to_string())?;
            let catalog = akita_schedules::ValidatedScheduleCatalog::from_artifact_bytes(
                &bytes,
                family.family_name(),
                &policy,
                family.ring_challenge_config,
            )
            .map_err(|e| e.to_string())?;
            let row = catalog
                .rows()
                .find(|r| r.profiles().final_group.group == PolynomialGroupLayout::singleton(30) && r.profiles().precommitteds.is_empty())
                .ok_or("row 30x1 missing")?;
            fixed_caps(&key, row.schedule(), &policy)?;
        }
        "plan" => {
            let variant = args.get(1).map(String::as_str).unwrap_or("canonical");
            if variant == "disabled" {
                policy.selective_l2_response_model = SelectiveL2ResponseModelId::Disabled;
            }
            let start = std::time::Instant::now();
            let planned = akita_planner::find_schedule(
                &key,
                (family.source_contract)().map_err(|e| e.to_string())?,
                &[],
                &policy,
                family.ring_challenge_config,
            )
            .map_err(|e| e.to_string())?;
            println!("planner_seconds\t{:.1}", start.elapsed().as_secs_f64());
            println!(
                "planner_estimate_bytes\t{}",
                planned.estimate.estimated_proof_payload_bytes().map_err(|e| e.to_string())?
            );
            let e = &planned.estimate;
            println!(
                "stage_bytes\troot_direct={}\troot_stage3={}\trecursive_direct={:?}\trecursive_stage3={:?}\tterminal_direct={}\tterminal_response={}\tnonce_max={}",
                e.estimated_root_direct_payload_bytes,
                e.estimated_root_stage3_payload_bytes,
                e.estimated_recursive_direct_payload_bytes,
                e.estimated_recursive_stage3_payload_bytes,
                e.estimated_terminal_direct_payload_bytes,
                e.estimated_terminal_response_payload_bytes,
                e.nonce_max_bytes
            );
            describe(&format!("planned variant={variant} env_W2={:?}", env::var("W2").ok()), &key, &planned.schedule, &policy);
        }
        _ => return Err("usage: w2_probe published | plan [canonical|disabled]".into()),
    }
    Ok(())
}
