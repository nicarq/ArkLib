//! SHA3-256 and SHAKE256 of FIPS 202, with no dependency.

const ROUND_CONSTANTS: [u64; 24] = [
    0x0000000000000001,
    0x0000000000008082,
    0x800000000000808a,
    0x8000000080008000,
    0x000000000000808b,
    0x0000000080000001,
    0x8000000080008081,
    0x8000000000008009,
    0x000000000000008a,
    0x0000000000000088,
    0x0000000080008009,
    0x000000008000000a,
    0x000000008000808b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000000080,
    0x000000000000800a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000000008080,
    0x0000000080000001,
    0x8000000080008008,
];
const ROTATIONS: [u32; 24] = [
    1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44,
];
const LANES: [usize; 24] = [
    10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1,
];
const RATE: usize = 136;
const SHA3_SUFFIX: u8 = 0x06;
const SHAKE_SUFFIX: u8 = 0x1f;

fn permute(state: &mut [u64; 25]) {
    for constant in ROUND_CONSTANTS {
        let mut parity = [0u64; 5];
        for x in 0..5 {
            parity[x] = state[x] ^ state[x + 5] ^ state[x + 10] ^ state[x + 15] ^ state[x + 20];
        }
        for x in 0..5 {
            let mix = parity[(x + 4) % 5] ^ parity[(x + 1) % 5].rotate_left(1);
            for y in 0..5 {
                state[5 * y + x] ^= mix;
            }
        }
        let mut carried = state[1];
        for (lane, rotation) in LANES.into_iter().zip(ROTATIONS) {
            let next = state[lane];
            state[lane] = carried.rotate_left(rotation);
            carried = next;
        }
        for y in 0..5 {
            let row = [
                state[5 * y],
                state[5 * y + 1],
                state[5 * y + 2],
                state[5 * y + 3],
                state[5 * y + 4],
            ];
            for x in 0..5 {
                state[5 * y + x] = row[x] ^ (!row[(x + 1) % 5] & row[(x + 2) % 5]);
            }
        }
        state[0] ^= constant;
    }
}

fn xor_byte(state: &mut [u64; 25], position: usize, byte: u8) {
    state[position / 8] ^= u64::from(byte) << (8 * (position % 8));
}

fn absorbed(input: &[u8], suffix: u8) -> [u64; 25] {
    let mut state = [0u64; 25];
    let mut position = 0;
    for &byte in input {
        xor_byte(&mut state, position, byte);
        position += 1;
        if position == RATE {
            permute(&mut state);
            position = 0;
        }
    }
    xor_byte(&mut state, position, suffix);
    xor_byte(&mut state, RATE - 1, 0x80);
    permute(&mut state);
    state
}

pub fn sha3_256(input: &[u8]) -> [u8; 32] {
    let state = absorbed(input, SHA3_SUFFIX);
    let mut out = [0u8; 32];
    for (chunk, lane) in out.as_chunks_mut::<8>().0.iter_mut().zip(state) {
        *chunk = lane.to_le_bytes();
    }
    out
}

/// The output stream of SHAKE256 on one input, read from its first byte.
pub struct Shake256 {
    state: [u64; 25],
    position: usize,
}

impl Shake256 {
    pub fn new(input: &[u8]) -> Self {
        Self {
            state: absorbed(input, SHAKE_SUFFIX),
            position: 0,
        }
    }

    pub fn next_byte(&mut self) -> u8 {
        if self.position == RATE {
            permute(&mut self.state);
            self.position = 0;
        }
        let byte = (self.state[self.position / 8] >> (8 * (self.position % 8))) as u8;
        self.position += 1;
        byte
    }

    pub fn next_word(&mut self) -> u32 {
        let bytes = [
            self.next_byte(),
            self.next_byte(),
            self.next_byte(),
            self.next_byte(),
        ];
        u32::from_le_bytes(bytes)
    }

    pub fn skip(&mut self, count: usize) {
        for _ in 0..count {
            self.next_byte();
        }
    }
}
