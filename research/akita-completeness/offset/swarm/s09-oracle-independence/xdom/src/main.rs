use sha3::{Digest, Sha3_256};
use shake::digest::{ExtendableOutput, Update, XofReader};
use shake::{Shake128, Shake256};
use spongefish::instantiations::Keccak;
use spongefish::{DuplexSpongeInit, DuplexSpongeInterface};

const RATE: usize = 136;

fn f1600(state: &mut [u8; 200]) {
    let mut words = [0u64; 25];
    for (i, w) in words.iter_mut().enumerate() {
        *w = u64::from_le_bytes(state[8 * i..8 * i + 8].try_into().unwrap());
    }
    keccak::Keccak::new().with_f1600(|f| f(&mut words));
    for (i, w) in words.iter().enumerate() {
        state[8 * i..8 * i + 8].copy_from_slice(&w.to_le_bytes());
    }
}

fn fips_pad(msg: &[u8], suffix: u8) -> Vec<u8> {
    let mut p = msg.to_vec();
    p.push(suffix);
    while p.len() % RATE != 0 {
        p.push(0);
    }
    let n = p.len();
    p[n - 1] |= 0x80;
    p
}

/// The byte string which, absorbed by the overwrite-mode duplex from the zero
/// state, walks the same permutation inputs as the XOR-mode sponge on `msg`.
fn overwrite_script(msg: &[u8], suffix: u8) -> Vec<u8> {
    let padded = fips_pad(msg, suffix);
    let mut state = [0u8; 200];
    let mut script = Vec::new();
    for (k, block) in padded.chunks(RATE).enumerate() {
        if k > 0 {
            f1600(&mut state);
        }
        for i in 0..RATE {
            state[i] ^= block[i];
        }
        script.extend_from_slice(&state[..RATE]);
    }
    script
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn tag(name: &[u8]) -> [u8; 32] {
    let mut t = [0u8; 32];
    t[..name.len()].copy_from_slice(name);
    t
}

fn shake256(msg: &[u8], n: usize) -> Vec<u8> {
    let mut x = Shake256::default();
    x.update(msg);
    let mut out = vec![0u8; n];
    x.finalize_xof().read(&mut out);
    out
}

fn session_id(tag_bytes: &[u8; 32]) -> [u8; 32] {
    let mut input = b"irtf-cfrg-fiat-shamir/session-id".to_vec();
    input.resize(168, 0);
    input.extend_from_slice(tag_bytes);
    let mut x = Shake128::default();
    x.update(&input);
    let mut out = [0u8; 32];
    x.finalize_xof().read(&mut out);
    out
}

fn main() {
    let t_dig = tag(b"akita-pcs/offset-digest/v9");
    let t_off = tag(b"akita-pcs/offset-xof/v9");
    let mut fails = 0;
    let mut check = |name: &str, ok: bool| {
        println!("{} {}", if ok { "PASS" } else { "FAIL" }, name);
        if !ok {
            fails += 1;
        }
    };

    // 1. H_dig at creation, d0 = SHA3-256(T_DIG), from the transcript sponge type.
    let d0 = Sha3_256::digest(t_dig);
    let mut s = Keccak::default();
    s.absorb(&overwrite_script(&t_dig, 0x06));
    let got: [u8; 32] = s.squeeze_array();
    check("spongefish Keccak, absorb(136 bytes) + squeeze(32) == SHA3-256(T_DIG)", got[..] == d0[..]);
    println!("     d0 = {}", hex(&d0));

    // 2. One H_dig update, a 2-block SHA3-256 input (72 + 96 bytes).
    let mut m = t_dig.to_vec();
    m.extend_from_slice(&d0);
    m.extend_from_slice(&96u64.to_le_bytes());
    m.extend_from_slice(&[0xA5u8; 96]);
    let d1 = Sha3_256::digest(&m);
    let script = overwrite_script(&m, 0x06);
    let mut s = Keccak::default();
    s.absorb(&script);
    let got: [u8; 32] = s.squeeze_array();
    check("spongefish Keccak on a computed 272-byte input == SHA3-256(T_DIG|d|LE64(96)|m), 2 blocks", got[..] == d1[..]);

    // 3. One H_off chunk, SHAKE256 on the 84-byte E0 input, 16384 output bytes.
    let mut x = t_off.to_vec();
    x.extend_from_slice(&d1);
    x.extend_from_slice(&[4, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    x.extend_from_slice(&3u32.to_le_bytes());
    assert_eq!(x.len(), 84);
    let want = shake256(&x, 16384);
    let mut s = Keccak::default();
    s.absorb(&overwrite_script(&x, 0x1f));
    let got = s.squeeze_boxed(16384);
    check("spongefish Keccak, absorb(136 bytes) + squeeze(16384) == SHAKE256(T_OFF|d|l|LE32(j)), 16384 bytes", got[..] == want[..]);

    // 4. The same through DuplexSpongeInit::init, when the 32-byte identifier is T_OFF.
    let mut s = <Keccak as DuplexSpongeInit>::init(&t_off);
    s.absorb(&overwrite_script(&x, 0x1f)[32..]);
    let got = s.squeeze_boxed(4096);
    check("init(session_id = T_OFF) + absorb(104 bytes) + squeeze == the same H_off stream", got[..] == want[..4096]);

    // 5. Session identifiers of the code against the two tags.
    let jolt = session_id(&tag(b"a16z/jolt-transcript/v2/sha3"));
    check("session-id derivation reproduces the jolt-transcript known answer e4f7c585...", hex(&jolt).starts_with("e4f7c5852bca4d0a508fe219af73803a6baecec21056d5c08f72f16c050f8792"));
    let sid = session_id(&tag(b"akita-pcs/standalone-session/v8"));
    let sid9 = session_id(&tag(b"akita-pcs/standalone-session/v9"));
    println!("     standalone session id (v8 tag) = {}", hex(&sid));
    println!("     standalone session id (v9 tag) = {}", hex(&sid9));
    println!("     T_DIG = {}", hex(&t_dig));
    println!("     T_OFF = {}", hex(&t_off));
    check("standalone session id (v8 and v9) differs from T_DIG and T_OFF in its first byte",
        sid[0] != t_dig[0] && sid[0] != t_off[0] && sid9[0] != t_dig[0] && sid9[0] != t_off[0] && jolt[0] != t_dig[0]);

    // 6. With the code's session id the first permutation input differs from both.
    let mut s = <Keccak as DuplexSpongeInit>::init(&sid);
    s.absorb(&overwrite_script(&x, 0x1f)[32..]);
    let got = s.squeeze_boxed(4096);
    check("init(standalone session id) + the same 104 bytes gives another stream", got[..] != want[..4096]);

    // 7. Trailing bytes: the unpadded duplex does not bind the length of its input.
    let mut a = Keccak::default();
    a.absorb(b"abc");
    let mut b = Keccak::default();
    b.absorb(b"abc\0\0\0\0\0");
    let (oa, ob): ([u8; 32], [u8; 32]) = (a.squeeze_array(), b.squeeze_array());
    check("absorb(\"abc\") and absorb(\"abc\" + 5 zero bytes) squeeze the same bytes from the zero state", oa == ob);

    std::process::exit(if fails == 0 { 0 } else { 1 });
}
