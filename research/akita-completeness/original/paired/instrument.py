import os
import subprocess
import tarfile
from io import BytesIO
from pathlib import Path

stock = Path(
    os.environ.get(
        "AKITA_SOURCE",
        Path.home() / ".cargo/git/checkouts/akita-deccb47facf8d8da/999b59f",
    )
)
archive = subprocess.check_output(
    ["git", "-C", stock, "archive", Path("pin").read_text().strip(), "crates"]
)
with tarfile.open(fileobj=BytesIO(archive)) as files:
    files.extractall("rust-old", filter="data")
root = Path("rust-old/crates")


def edit(name, needle, replacement, n=1):
    p = root / ("akita-" + name)
    s = p.read_text()
    assert s.count(needle) == n, (p, needle, s.count(needle))
    p.write_text(s.replace(needle, replacement))


driver = "pcs/examples/measure_opening.rs"
(root / ("akita-" + driver)).write_bytes(Path("driver.rs").read_bytes())
edit(
    driver,
    "    let backend = Arc::new",
    """    let dir = std::path::PathBuf::from(std::env::var("RUN_FOLDER")?);
    let packed = setup.expanded.shared_matrix.as_field_slice().iter()
        .flat_map(|x| u32::try_from(x.to_u128_checked().unwrap()).unwrap().to_le_bytes())
        .collect::<Vec<u8>>();
    std::fs::write(dir.join("setup.u32"), packed)?;
    let backend = Arc::new""",
)
edit(
    driver,
    "    let verifier = scheme.verifier",
    """    if std::env::var_os("PAIR_TAPE").is_some() {
        println!("simulation_complete=true verified=NA input={input} seed={seed} nv={nv} elapsed_ms={}",started.elapsed().as_millis());
        return Ok(());
    }
    let verifier = scheme.verifier""",
)

setup = "types/src/proof/setup/range.rs"
edit(
    setup,
    """    for value in output {
        *value = F::random(&mut rng);
    }""",
    """    for value in output.iter_mut() {
        *value = F::random(&mut rng);
    }
    if let Ok(index) = std::env::var("PAIR_INDEX") {
        let index = index.parse::<usize>().unwrap();
        let start = page * seed.derivation.page_field_elements() + offset;
        if (start..start+output.len()).contains(&index) {
            let ticket = std::env::var("PAIR_REPLACEMENT").unwrap().parse::<u64>().unwrap();
            let mut key = [0x4du8;32];
            key[..8].copy_from_slice(&ticket.to_le_bytes());
            key[8..16].copy_from_slice(&(index as u64).to_le_bytes());
            let alt = AkitaSetupSeed::from(key);
            let mut alt_rng = SetupSeedPageXof::new::<F>(&alt,0);
            output[index-start] = F::random(&mut alt_rng);
        }
    }""",
)

stream = "transcript/src/proof_stream.rs"
edit(
    stream,
    "        self.work = Some(FoldWork {",
    """        eprintln!("preview {} {} {:02x?} {:02x?}", self.nonce, bits, self.state.narg_string(), sponge_fingerprint(&self.state.duplex_sponge_state));
        self.work = Some(FoldWork {""",
)
edit(
    "transcript/src/lib.rs",
    "pub use proof_stream::{new_prover_channel, FoldPreview, FoldWork};",
    """pub use proof_stream::{new_prover_channel, FoldPreview, FoldWork};
#[cfg(feature = "prover")]
pub fn audit_slot(state: &ProverChannel) -> [u8;32] {
    use spongefish::DuplexSpongeInterface;
    state.duplex_sponge_state.clone().squeeze_array()
}""",
)
replay = "types/src/transcript_grinding/replay.rs"
edit(
    replay,
    """        self.invalid = true;
    }

    fn grind_query(&mut self, site: GrindingSite) -> Result<(), AkitaError> {
        let result = self.grind_query_inner(site, GrindingQueryKind::ProofOfWork);""",
    """        self.invalid = true;
    }

    fn grind_query(&mut self, site: GrindingSite) -> Result<(), AkitaError> {
        self.measure_slot(site);
        let start = self.state.narg_string().len();
        let result = self.grind_query_inner(site, GrindingQueryKind::ProofOfWork);
        eprintln!("field {:02x?} {:02x?}", &self.state.narg_string()[start..], akita_transcript::audit_slot(self.state));
        """,
)
edit(
    replay,
    """    fn grind_query_inner(
        &mut self,
        site: GrindingSite,
        kind: GrindingQueryKind,
    ) -> Result<(), AkitaError> {
        self.proof_of_work""",
    """    pub fn measure_slot(&mut self, site: GrindingSite) {
        let i = self.cursor.run_index;
        let j = self.cursor.run_offset;
        if let Ok(tape) = std::env::var("PAIR_TAPE") {
            let label = format!("measurement/v1/{tape}/{i}/{j}/{site:?}");
            self.state.duplex_sponge_state = akita_transcript::new_prover_channel(label.as_bytes()).duplex_sponge_state;
        }
        eprintln!("slot {i} {j} {site:?} {:02x?}", akita_transcript::audit_slot(self.state));
    }

    fn grind_query_inner(
        &mut self,
        site: GrindingSite,
        kind: GrindingQueryKind,
    ) -> Result<(), AkitaError> {
        self.proof_of_work""",
)
fold = "prover/src/protocol/fold_grind.rs"
edit(
    fold,
    "    let site = akita_params::GrindingSite::FoldResponse { level };",
    """    let site = akita_params::GrindingSite::FoldResponse { level };
    grinding.measure_slot(site);""",
    2,
)
edit(
    fold,
    "    grinding.commit_fold_response(site, work)?;",
    """    eprintln!("kept {level} {nonce}");
    grinding.commit_fold_response(site, work)?;""",
    2,
)
edit(
    fold,
    "let mut preview_state = grinding.preview_fold_response(site, nonce)?;",
    """akita_challenges::pair::mark(level, nonce);
            let mut preview_state = grinding.preview_fold_response(site, nonce)?;""",
    2,
)
mod = "challenges/src/lib.rs"
p = root / ("akita-" + mod)
p.write_text(
    p.read_text()
    + """
pub mod pair {
    use std::sync::atomic::{AtomicU32, Ordering::SeqCst};
    static LEVEL: AtomicU32 = AtomicU32::new(99);
    static NONCE: AtomicU32 = AtomicU32::new(99);
    pub fn mark(level:u32, nonce:u32) {
        LEVEL.store(level,SeqCst);
        NONCE.store(nonce,SeqCst);
        eprintln!("try {level} {nonce}");
    }
    pub fn index() -> (u32,u32) { (LEVEL.load(SeqCst),NONCE.load(SeqCst)) }
    pub fn save(tag:&str, bytes:&[u8]){
        let (l,n)=index();
        let dir = std::path::PathBuf::from(std::env::var("RUN_FOLDER").unwrap());
        let name = dir.join(format!("L{l}_n{n}_{tag}"));
        assert!(!name.exists(), "unexpected additional probe {name:?}");
        std::fs::write(name,bytes).unwrap();
    }
    pub fn probe(challenges:&[crate::SparseChallenge], z:&[i32]){
        let mut mask = Vec::new();
        for challenge in challenges {
            mask.extend_from_slice(&(challenge.positions.len() as u32).to_le_bytes());
            for (&p,&c) in challenge.positions.iter().zip(challenge.coeffs.iter()){
                mask.extend_from_slice(&(p as u32).to_le_bytes());
                mask.extend_from_slice(&(c as i32).to_le_bytes());
            }
        }
        save("mask",&mask);
        save("z.i32",&z.iter().flat_map(|v| v.to_le_bytes()).collect::<Vec<_>>());
    }
}
"""
)
kernel = "cpu-backend/src/opaque/recursive/witness/recursive_kernels.rs"
edit(
    kernel,
    "                let source = SuffixWitnessBatchView {",
    """                let (l,n)=akita_challenges::pair::index();
                if l>=2 && n==0 {
                    let flat = witness.committed.as_ref().unwrap_or(&witness.logical);
                    eprintln!("source {l} {} {} {:?} {}",flat.digits.len(),flat.live_coeff_len,flat.committed_coeff_len,witness.committed.is_some());
                    akita_challenges::pair::save("input.i8",&flat.digits.iter().map(|d| d as u8).collect::<Vec<_>>());
                }
                let source = SuffixWitnessBatchView {""",
    2,
)
probe = "cpu-backend/src/opaque/fold.rs"
for needle in [
    "    let Some((fold, observed_l2_sq)) =",
    "    let mut observed_l2_sq = (plan.acceptance().response_l2_sq_cap().is_some()",
]:
    edit(
        probe,
        needle,
        """    akita_challenges::pair::probe(plan.challenges().as_slice(),responses.global.centered_coeffs_flat());
"""
        + needle,
    )
edit(
    setup,
    '    if let Ok(index) = std::env::var("PAIR_INDEX") {',
    """    if let Ok(path) = std::env::var("PAIR_UNIFORM_FILE") {
        assert!(std::env::var_os("PAIR_TAPE").is_some());
        assert!(std::env::var_os("PAIR_INDEX").is_none());
        static RAW: std::sync::OnceLock<Vec<u8>> = std::sync::OnceLock::new();
        let full = RAW.get_or_init(|| std::fs::read(path).unwrap());
        let start = page * seed.derivation.page_field_elements() + offset;
        let end=start+output.len();
        for (dst,src) in output.iter_mut().zip(full[4*start..4*end].chunks_exact(4)) {
            let x = u32::from_le_bytes(src.try_into().unwrap());
            assert!(x<4_294_967_197);
            *dst = F::from_u128_reduced(u128::from(x));
        }
    }
    if let Ok(index) = std::env::var("PAIR_INDEX") {""",
)
edit(
    replay,
    """        if let Ok(tape) = std::env::var("PAIR_TAPE") {
            let label = format!("measurement/v1/{tape}/{i}/{j}/{site:?}");
            self.state.duplex_sponge_state = akita_transcript::new_prover_channel(label.as_bytes()).duplex_sponge_state;
        }""",
    """        if let Some(control) = self.detached_slot(site) {
            self.state.duplex_sponge_state = control.duplex_sponge_state;
        }""",
)
edit(
    replay,
    "    pub fn measure_slot(&mut self, site: GrindingSite) {",
    """    fn detached_slot(&self,site:GrindingSite) -> Option<ProverChannel> {
        let tape=std::env::var("PAIR_TAPE").ok()?;
        let i=self.cursor.run_index;
        let j=self.cursor.run_offset;
        let mut label=format!("measurement/v1/{tape}/{i}/{j}/{site:?}").into_bytes();
        if let Ok(path)=std::env::var("PAIR_DOMAINS") {
            static SEEDS:std::sync::OnceLock<Vec<u8>>=std::sync::OnceLock::new();
            let seeds=SEEDS.get_or_init(||std::fs::read(path).unwrap());
            assert_eq!(j,0);
            label.extend_from_slice(&seeds[32*i..32*(i+1)]);
        }
        Some(akita_transcript::new_prover_channel(&label))
    }

    pub fn measure_slot(&mut self, site: GrindingSite) {""",
)
edit(
    replay,
    "        let mut preview = FoldPreview::new(self.state, counter);",
    """        if let Some(control)=self.detached_slot(site) {
            assert_eq!(akita_transcript::audit_slot(&control),akita_transcript::audit_slot(self.state));
            eprintln!("control {} {}",site.level(),counter);
        }
        let mut preview = FoldPreview::new(self.state, counter);""",
)
edit(
    "transcript/src/proof_stream/channel.rs",
    "        FieldTranscript::<E>::challenge_vector(self, len).map_err(|_| {",
    """        use spongefish::DuplexSpongeInterface;
        let mut raw=vec![0u8; E::challenge_bytes(len).unwrap()];
        self.duplex_sponge_state.clone().squeeze(&mut raw);
        eprintln!("rawfield {len} {:02x?}",raw);
        FieldTranscript::<E>::challenge_vector(self, len).map_err(|_| {""",
)
edit(
    stream,
    "        self.state.verifier_message_as(len, decode)",
    """        self.state.verifier_message_as(len, |bytes| {
            eprintln!("rawpreview {len} {:02x?}",bytes);
            decode(bytes)
        })""",
)
