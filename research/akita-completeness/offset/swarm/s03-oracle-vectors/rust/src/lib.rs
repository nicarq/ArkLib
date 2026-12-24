//! Offset derivation of the edited Akita protocol F' (soundness-final.md E0), with no Akita
//! dependency. Choices the text leaves open are fixed as report.md Section 3 lists them.

pub mod keccak;

use keccak::{sha3_256, Shake256};

pub const Q: u32 = u32::MAX - 98;
pub const CHUNK: usize = 4096;
pub const CAP: usize = 8;
pub const XOF_INPUT_BYTES: usize = 84;

pub const RESP: u32 = 1;
pub const T: u32 = 2;
pub const F1: u32 = 3;
pub const F2: u32 = 4;
pub const E: u32 = 5;
pub const H1: u32 = 6;
pub const H2: u32 = 7;

pub type Digest = [u8; 32];
pub type SiteTag = [u8; 16];

/// `name` zero-padded to 32 bytes. Panics when `name` is longer.
pub fn protocol_tag(name: &[u8]) -> [u8; 32] {
    let mut tag = [0u8; 32];
    tag[..name.len()].copy_from_slice(name);
    tag
}

pub fn t_dig() -> [u8; 32] {
    protocol_tag(b"akita-pcs/offset-digest/v9")
}

pub fn t_off() -> [u8; 32] {
    protocol_tag(b"akita-pcs/offset-xof/v9")
}

pub fn digest_init_input() -> Vec<u8> {
    t_dig().to_vec()
}

pub fn digest_step_input(d: &Digest, message: &[u8]) -> Vec<u8> {
    let mut input = Vec::with_capacity(72 + message.len());
    input.extend_from_slice(&t_dig());
    input.extend_from_slice(d);
    input.extend_from_slice(&(message.len() as u64).to_le_bytes());
    input.extend_from_slice(message);
    input
}

pub fn digest_init() -> Digest {
    sha3_256(&digest_init_input())
}

pub fn digest_step(d: &Digest, message: &[u8]) -> Digest {
    sha3_256(&digest_step_input(d, message))
}

pub fn site_tag(level: u32, object: u32, group: u32) -> SiteTag {
    let mut tag = [0u8; 16];
    tag[..4].copy_from_slice(&level.to_le_bytes());
    tag[4..8].copy_from_slice(&object.to_le_bytes());
    tag[8..12].copy_from_slice(&group.to_le_bytes());
    tag
}

pub fn xof_input(d: &Digest, tag: &SiteTag, chunk: u32) -> [u8; XOF_INPUT_BYTES] {
    let mut input = [0u8; XOF_INPUT_BYTES];
    input[..32].copy_from_slice(&t_off());
    input[32..64].copy_from_slice(d);
    input[64..80].copy_from_slice(tag);
    input[80..].copy_from_slice(&chunk.to_le_bytes());
    input
}

pub fn stream(d: &Digest, tag: &SiteTag, chunk: u32) -> Shake256 {
    Shake256::new(&xof_input(d, tag, chunk))
}

/// The response window of a level: `(span, low)` with offsets `low + (byte mod span)`.
/// `None` outside levels 2 to 5, which have no response offsets.
pub fn window(level: u32) -> Option<(u32, i32)> {
    match level {
        2 => Some((256, -136)),
        3 => Some((32, -16)),
        4 | 5 => Some((64, -32)),
        _ => None,
    }
}

pub fn window_offset(level: u32, byte: u8) -> Option<i32> {
    let (span, low) = window(level)?;
    Some(low + (u32::from(byte) % span) as i32)
}

/// The first `n` response offsets of `level`, or `None` outside levels 2 to 5.
pub fn window_offsets(d: &Digest, level: u32, group: u32, n: usize) -> Option<Vec<i32>> {
    window(level)?;
    let tag = site_tag(level, RESP, group);
    let mut out = Vec::with_capacity(n);
    for chunk in 0..n.div_ceil(CHUNK) {
        let mut bytes = stream(d, &tag, chunk as u32);
        for _ in 0..CHUNK.min(n - chunk * CHUNK) {
            out.push(window_offset(level, bytes.next_byte())?);
        }
    }
    Some(out)
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Draw {
    pub value: u32,
    pub words: usize,
    pub rejected: usize,
    pub fell_back: bool,
}

/// One element of `Z_q` from at most `CAP` words: the first word below `q`, else the last
/// word read reduced mod `q`. Panics when `q` is 0.
pub fn zq_draw(next_word: impl FnMut() -> u32, q: u32) -> Draw {
    zq_draw_capped(next_word, q, CAP)
}

/// [`zq_draw`] with `cap` words in place of `CAP`. Panics when `q` or `cap` is 0.
pub fn zq_draw_capped(mut next_word: impl FnMut() -> u32, q: u32, cap: usize) -> Draw {
    assert!(cap > 0, "a draw reads at least one word");
    let mut word = 0;
    for read in 1..=cap {
        word = next_word();
        if word < q {
            return Draw {
                value: word,
                words: read,
                rejected: read - 1,
                fell_back: false,
            };
        }
    }
    Draw {
        value: word % q,
        words: cap,
        rejected: cap,
        fell_back: true,
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ZqSite {
    pub values: Vec<u32>,
    pub words: usize,
    pub rejected: usize,
    pub fallbacks: usize,
    pub first_rejection: Option<(usize, u32)>,
}

/// The first `n` elements of the site `tag` modulo `q`. The protocol uses `q = Q`.
pub fn zq_offsets(d: &Digest, tag: &SiteTag, n: usize, q: u32) -> ZqSite {
    let mut site = ZqSite::default();
    for chunk in 0..n.div_ceil(CHUNK) {
        let mut words = stream(d, tag, chunk as u32);
        for _ in 0..CHUNK.min(n - chunk * CHUNK) {
            let mut first_word = None;
            let draw = zq_draw(
                || {
                    let word = words.next_word();
                    first_word.get_or_insert(word);
                    word
                },
                q,
            );
            if draw.rejected > 0 && site.first_rejection.is_none() {
                site.first_rejection = Some((site.values.len(), first_word.unwrap_or_default()));
            }
            site.values.push(draw.value);
            site.words += draw.words;
            site.rejected += draw.rejected;
            site.fallbacks += usize::from(draw.fell_back);
        }
    }
    site
}
