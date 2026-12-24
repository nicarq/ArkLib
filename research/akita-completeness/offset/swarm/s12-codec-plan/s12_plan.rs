use std::fs;
use std::path::PathBuf;

use akita_config::proof_optimized::fp32;
use akita_params::{GrindingQueryKind, PolynomialGroupLayout};
use akita_planner::generated_families::ALL_GENERATED_FAMILIES;

fn main() -> Result<(), String> {
    let family = ALL_GENERATED_FAMILIES
        .iter()
        .find(|f| f.family_name() == "fp32_dense")
        .ok_or("no fp32_dense family")?;
    let policy = (family.policy)();
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../artifacts/schedules/fp32_dense.aks");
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
        .find(|r| {
            r.profiles().final_group.group == PolynomialGroupLayout::singleton(30)
                && r.profiles().precommitteds.is_empty()
        })
        .ok_or("row 30x1 missing")?;
    let layout = row.profiles().opening_layout().map_err(|e| e.to_string())?;
    println!(
        "layout groups={} total_polys={} requires_row_batch_challenge={}",
        layout.num_groups(),
        layout.num_total_polynomials(),
        layout.requires_row_batch_challenge()
    );
    println!(
        "root opening_method={:?} recursive_folds={}",
        row.schedule().root.params.opening_method(),
        row.schedule().recursive_folds.len()
    );
    for (i, f) in row.schedule().recursive_folds.iter().enumerate() {
        println!(
            "L{} opening_method={:?} setup_prefix={}",
            i + 1,
            f.params.opening_method(),
            f.params.setup_prefix().is_some()
        );
    }
    let mode = std::env::args().nth(1).unwrap_or_else(|| "published".into());
    let planned;
    let schedule: &akita_params::FoldSchedule = if mode == "plan" {
        let key = akita_params::ScheduleLookupKey::single(PolynomialGroupLayout::singleton(30));
        planned = akita_planner::find_schedule(
            &key,
            (family.source_contract)().map_err(|e| e.to_string())?,
            &[],
            &policy,
            family.ring_challenge_config,
        )
        .map_err(|e| e.to_string())?;
        &planned.schedule
    } else {
        row.schedule()
    };
    println!("mode={mode} schedule_equals_published={}", schedule == row.schedule());
    {
        let mut fams = Vec::new();
        let g = schedule.root.params.final_group();
        fams.push(("L0".to_string(), g.fold_challenge_family().map_err(|e| e.to_string())?, g.profile.blocks.live_blocks, format!("{:?}", g.inner_commit_matrix_params().security_route())));
        for (i, f) in schedule.recursive_folds.iter().enumerate() {
            let g = f.params.final_group();
            fams.push((format!("L{}", i + 1), g.fold_challenge_family().map_err(|e| e.to_string())?, g.profile.blocks.live_blocks, format!("{:?}", g.inner_commit_matrix_params().security_route())));
        }
        let t = &schedule.terminal;
        fams.push(("T".to_string(), t.fold_challenge_family().map_err(|e| e.to_string())?, t.blocks.live_blocks, format!("l2_cap={:?}", t.response_l2_sq_cap())));
        for (name, fam, count, route) in fams {
            let s = fam.stream(count).map_err(|e| e.to_string())?;
            println!(
                "fold_family\t{name}\tring_d={}\tpm1={}\tpm2={}\trejection={:?}\tcount={count}\tcandidates={}\tcandidate_bits={}\tmessage_len={}\tset_bits={}\troute={route}",
                fam.ring_d(), fam.config().count_pm1, fam.config().count_pm2, fam.rejection(), s.candidates(), s.candidate_bits(), s.message_len(), s.set_bits()
            );
        }
    }
    let plan = akita_config::derive_transcript_grinding_plan::<fp32::Dense>(
        schedule,
        &layout,
        None,
    )
    .map_err(|e| e.to_string())?;
    let planner_plan = akita_params::derive_transcript_grinding_plan_from_public_shape(
        schedule,
        &layout,
        policy.transcript_grinding_order().map_err(|e| e.to_string())?,
        policy.claim_ext_degree,
        None,
    )
    .map_err(|e| e.to_string())?;
    println!(
        "config_plan_equals_planner_plan={}",
        plan.runs() == planner_plan.runs()
    );
    println!(
        "runs={} expanded_query_count={} total_nonce_bits={} nonce_max_bytes={}",
        plan.runs().len(),
        plan.expanded_query_count(),
        plan.total_nonce_bits(),
        plan.nonce_max_bytes()
    );
    let mut field_messages_before_l0_response = 0u64;
    let mut seen_l0_response = false;
    let mut field_messages_total = 0u64;
    for (index, run) in plan.runs().iter().enumerate() {
        let draws_field = matches!(run.kind(), GrindingQueryKind::ProofOfWork);
        if draws_field {
            field_messages_total += run.multiplicity();
        }
        if matches!(run.site(), akita_params::GrindingSite::FoldResponse { level: 0 }) {
            seen_l0_response = true;
        }
        if !seen_l0_response && draws_field {
            field_messages_before_l0_response += run.multiplicity();
        }
        println!(
            "{index}\t{:?}\tkind={:?}\tmult={}\tgrind_bits={}\tnonce_bits={}\tloss={}",
            run.site(),
            run.kind(),
            run.multiplicity(),
            run.grind_bits(),
            run.nonce_bits(),
            run.loss_factor()
        );
    }
    println!("proof_of_work_entries_total={field_messages_total}");
    println!("proof_of_work_entries_before_first_FoldResponse_L0={field_messages_before_l0_response}");
    println!(
        "first_run={:?}",
        plan.runs().first().map(|r| (r.site(), r.kind()))
    );
    let bound = akita_schedules::expanded_schedule_proof_bound(
        &akita_params::ScheduleLookupKey::single(PolynomialGroupLayout::singleton(30)),
        schedule,
        &policy,
    )
    .map_err(|e| e.to_string())?;
    let estimate = akita_schedules::expanded_schedule_proof_estimate_bytes(
        &akita_params::ScheduleLookupKey::single(PolynomialGroupLayout::singleton(30)),
        schedule,
        &policy,
    )
    .map_err(|e| e.to_string())?;
    println!("published_expanded_schedule_proof_bound={bound}");
    println!("published_expanded_schedule_proof_estimate_bytes={estimate}");
    Ok(())
}
