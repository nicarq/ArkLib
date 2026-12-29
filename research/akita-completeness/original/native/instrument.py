from pathlib import Path


def edit(path, target, extra, n=1):
    p = Path("rust-old/crates/akita-" + path)
    s = p.read_text()
    assert s.count(target) == n
    p.write_text(s.replace(target, target + extra))


edit(
    "prover/src/protocol/fold_grind.rs",
    "|nonce| {\n            let mut preview_state = grinding.preview_fold_response(site, nonce)?;",
    """
            akita_challenges::s11::set(level,nonce);""",
)
edit(
    "prover/src/protocol/fold_grind.rs",
    "first_jointly_accepted_nonce(max_grind_attempts, |nonce| {",
    """
            akita_challenges::s11::set(level,nonce);""",
)
edit(
    "prover/src/protocol/fold_grind.rs",
    "    grinding.commit_fold_response(site, work)?;",
    """
    eprintln!("selected {level} {nonce}");""",
    2,
)
edit(
    "cpu-backend/src/opaque/recursive/witness/recursive_kernels.rs",
    "    let protocol_point = plan.point();",
    """
    let coordinates:Vec<u64>=protocol_point.iter().flat_map(|e| (0..E::DEGREE).map(move |i| e.base_coefficient(i).to_u64_checked().unwrap())).collect();
    akita_challenges::s11::write(&format!("point{}.u64",source.live_coeff_len()),&akita_challenges::s11::u64s(coordinates.into_iter()));
    eprintln!("point {} {} {} {}",source.live_coeff_len(),protocol_point.len(),plan.alpha_bits(),E::DEGREE);""",
)
edit(
    "pcs/examples/measure_opening.rs",
    "    let setup = scheme.setup_prover(nv, 1)?;",
    """
    let dir=std::path::PathBuf::from(std::env::var("RUN_FOLDER")?);
    let x=setup.expanded.shared_matrix.as_field_slice().iter().flat_map(|x|(x.to_u128_checked().unwrap() as u32).to_le_bytes()).collect::<Vec<_>>();
    std::fs::write(dir.join("tape.u32"),x)?;
    let x=base_point.iter().flat_map(|x|(x.to_u128_checked().unwrap() as u32).to_le_bytes()).collect::<Vec<_>>();
    std::fs::write(dir.join("point0.u32"),x)?;
    for i in 0..4 { for j in 0..4 {
        let u=E::from_base_fn(|l| F::from_u128_reduced(u128::from(l==i)));
        let v=E::from_base_fn(|l| F::from_u128_reduced(u128::from(l==j)));
        let w=u*v;
        eprintln!("basis {i} {j} {:?}",(0..4).map(|r| w.base_coefficient(r).to_u128_checked().unwrap()).collect::<Vec<_>>());
    }}""",
)
edit(
    "challenges/src/sampler/op_norm.rs",
    "        let (base_cos, base_sin, eps_root) = base_tables(d, q);",
    """
        crate::s11::write_once(&format!("roots{d}_{q}.txt"),||format!("{eps_root}\\n{base_cos:?}\\n{base_sin:?}\\n").into_bytes());""",
)
