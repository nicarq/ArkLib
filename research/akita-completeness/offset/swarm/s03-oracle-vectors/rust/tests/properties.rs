use offset_oracle::keccak::{sha3_256, Shake256};
use offset_oracle::{
    digest_init, digest_init_input, digest_step, digest_step_input, site_tag, t_dig, t_off,
    window, window_offset, window_offsets, xof_input, zq_draw, zq_draw_capped, zq_offsets, CAP, Q,
    XOF_INPUT_BYTES,
};
use std::collections::HashSet;

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn is_prefix(a: &[u8], b: &[u8]) -> bool {
    a.len() <= b.len() && b[..a.len()] == *a
}

fn prefix_comparable(a: &[u8], b: &[u8]) -> bool {
    is_prefix(a, b) || is_prefix(b, a)
}

fn low_digit(base: i64, x: i64) -> i64 {
    (x + base / 2).rem_euclid(base) - base / 2
}

fn draws_from(words: &[u32], q: u32, cap: usize, count: usize) -> Vec<u32> {
    let mut position = 0;
    (0..count)
        .map(|_| {
            zq_draw_capped(
                || {
                    let word = words.get(position).copied().unwrap_or(0);
                    position += 1;
                    word
                },
                q,
                cap,
            )
            .value
        })
        .collect()
}

fn for_each_tuple(radix: u32, length: usize, mut visit: impl FnMut(&[u32])) {
    let mut tuple = vec![0u32; length];
    loop {
        visit(&tuple);
        let mut slot = 0;
        while slot < length && tuple[slot] == radix - 1 {
            tuple[slot] = 0;
            slot += 1;
        }
        if slot == length {
            return;
        }
        tuple[slot] += 1;
    }
}

fn closed_form_counts(radix: u64, q: u64, cap: u32) -> Vec<u64> {
    let rejecting = radix - q;
    let accepted: u64 = (0..cap)
        .map(|i| rejecting.pow(i) * radix.pow(cap - 1 - i))
        .sum();
    (0..q)
        .map(|x| {
            let fallback = (q..radix).filter(|w| w % q == x).count() as u64;
            accepted + rejecting.pow(cap - 1) * fallback
        })
        .collect()
}

#[test]
fn keccak_matches_fips_202_answers() {
    assert_eq!(
        hex(&sha3_256(b"")),
        "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a"
    );
    assert_eq!(
        hex(&sha3_256(b"abc")),
        "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532"
    );
    let mut empty = Shake256::new(b"");
    let head: Vec<u8> = (0..32).map(|_| empty.next_byte()).collect();
    assert_eq!(
        hex(&head),
        "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f"
    );
}

#[test]
fn capped_draw_has_the_closed_form_law_on_every_enumerated_parameter_set() {
    for (radix, q, cap) in [(4u32, 3u32, 8usize), (5, 3, 8), (7, 3, 8), (8, 5, 4), (16, 13, 3), (11, 2, 5)] {
        let mut counts = vec![0u64; q as usize];
        for_each_tuple(radix, cap, |words| {
            counts[draws_from(words, q, cap, 1)[0] as usize] += 1;
        });
        assert_eq!(
            counts,
            closed_form_counts(u64::from(radix), u64::from(q), cap as u32),
            "radix {radix} q {q} cap {cap}"
        );
    }
}

#[test]
fn consecutive_draws_from_one_stream_are_independent() {
    for (radix, q, cap) in [(5u32, 3u32, 3usize), (4, 3, 4), (7, 5, 3)] {
        let single = closed_form_counts(u64::from(radix), u64::from(q), cap as u32);
        let mut joint = vec![0u64; (q * q) as usize];
        for_each_tuple(radix, 2 * cap, |words| {
            let pair = draws_from(words, q, cap, 2);
            joint[(pair[0] * q + pair[1]) as usize] += 1;
        });
        for x in 0..q as usize {
            for y in 0..q as usize {
                assert_eq!(joint[x * q as usize + y], single[x] * single[y]);
            }
        }
    }
}

#[test]
fn draw_is_total_and_lands_in_zq() {
    let mut state = 0x9e3779b97f4a7c15u64;
    let mut next = move || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    for q in [1u32, 2, 3, 97, 1 << 31, (1 << 31) + 1, Q - 1, Q, Q + 1, u32::MAX] {
        for _ in 0..200_000 {
            let mode = next() % 4;
            let draw = zq_draw(
                || match mode {
                    0 => next() as u32,
                    1 => u32::MAX,
                    2 => q.saturating_add((next() % 99) as u32),
                    _ => q.wrapping_sub((next() % 3) as u32),
                },
                q,
            );
            assert!(draw.value < q && (1..=CAP).contains(&draw.words));
            assert_eq!(draw.fell_back, draw.rejected == CAP);
        }
    }
    assert_eq!(zq_draw(|| u32::MAX, Q).value, 98);
    assert_eq!(zq_draw(|| Q, Q).value, 0);
}

#[test]
fn fallback_output_covers_exactly_the_residues_below_99() {
    let outputs: HashSet<u32> = (Q..=u32::MAX).map(|w| zq_draw(|| w, Q).value).collect();
    assert_eq!(outputs, (0..99).collect());
}

#[test]
fn window_bytes_are_exactly_uniform_and_low_digits_are_uniform_after_the_offset() {
    for (level, base, digits, low, high) in [(2u32, 16i64, 2u32, -136i64, 119i64), (3, 32, 1, -16, 15), (4, 64, 1, -32, 31), (5, 64, 1, -32, 31)] {
        let (span, window_low) = window(level).unwrap();
        assert_eq!((i64::from(span), i64::from(window_low)), (high - low + 1, low));
        assert_eq!(i64::from(span), base.pow(digits));
        let offsets: Vec<i64> = (0..=255u8)
            .map(|b| i64::from(window_offset(level, b).unwrap()))
            .collect();
        for value in low..=high {
            let hits = offsets.iter().filter(|&&o| o == value).count() as i64;
            assert_eq!(hits, 256 / i64::from(span));
        }
        for z in -5000i64..=5000 {
            let mut seen = vec![0i64; span as usize];
            for &o in &offsets {
                let mut y = z + o;
                let mut cell = 0;
                for _ in 0..digits {
                    let digit = low_digit(base, y);
                    cell = cell * base + (digit + base / 2);
                    y = (y - digit) / base;
                }
                seen[cell as usize] += 1;
            }
            assert!(seen.iter().all(|&c| c == 256 / i64::from(span)), "level {level} z {z}");
        }
    }
    assert!(window(0).is_none() && window(1).is_none() && window(6).is_none());
    assert!(window_offsets(&digest_init(), 1, 0, 4).is_none());
}

#[test]
fn offsets_of_a_site_do_not_depend_on_the_requested_length() {
    let d = digest_step(&digest_init(), b"statement");
    let long = window_offsets(&d, 3, 0, 9000).unwrap();
    for n in [0usize, 1, 4095, 4096, 4097, 8192] {
        assert_eq!(window_offsets(&d, 3, 0, n).unwrap(), long[..n]);
    }
    let tag = site_tag(1, 2, 0);
    let long = zq_offsets(&d, &tag, 9000, 1 << 31).values;
    for n in [0usize, 1, 4095, 4096, 4097, 8192] {
        assert_eq!(zq_offsets(&d, &tag, n, 1 << 31).values, long[..n]);
    }
}

#[test]
fn xof_inputs_have_one_length_and_are_injective_in_the_address() {
    let edge = [0u32, 1, 2, 5, 7, 255, 256, 65536, 1 << 24, u32::MAX];
    let digests = [digest_init(), digest_step(&digest_init(), b""), [0u8; 32]];
    let mut seen = HashSet::new();
    let mut count = 0;
    for d in &digests {
        for level in edge {
            for object in edge {
                for group in edge {
                    for chunk in edge {
                        let input = xof_input(d, &site_tag(level, object, group), chunk);
                        assert_eq!(input.len(), XOF_INPUT_BYTES);
                        seen.insert(input);
                        count += 1;
                    }
                }
            }
        }
    }
    assert_eq!(seen.len(), count);
}

#[test]
fn digest_step_inputs_are_prefix_free_but_the_creation_input_prefixes_all_of_them() {
    let digests = [digest_init(), [0u8; 32], [0xffu8; 32]];
    let mut eight_zero = vec![0u8; 8];
    eight_zero.extend_from_slice(b"x");
    let messages: Vec<Vec<u8>> = vec![
        vec![],
        vec![0],
        vec![0; 8],
        vec![0; 16],
        1u64.to_le_bytes().to_vec(),
        eight_zero,
        b"ab".to_vec(),
        b"abc".to_vec(),
        vec![7; 136],
    ];
    let mut inputs = Vec::new();
    for d in &digests {
        for m in &messages {
            inputs.push(digest_step_input(d, m));
        }
    }
    for (i, a) in inputs.iter().enumerate() {
        for (j, b) in inputs.iter().enumerate() {
            assert!(i == j || !prefix_comparable(a, b));
        }
    }
    let creation = digest_init_input();
    assert!(inputs.iter().all(|step| is_prefix(&creation, step) && creation.len() < step.len()));
    assert!(inputs.iter().all(|step| step.len() >= 72) && creation.len() == 32);
}

#[test]
fn no_digest_input_is_prefix_comparable_with_an_xof_input() {
    let first_difference = t_dig().iter().zip(t_off()).position(|(a, b)| *a != b);
    assert_eq!(first_difference, Some(17));
    let xof = xof_input(&digest_init(), &site_tag(0, 5, 0), 0);
    assert!(!prefix_comparable(&digest_init_input(), &xof));
    assert!(!prefix_comparable(&digest_step_input(&digest_init(), &[0u8; 12]), &xof));
}

#[test]
fn message_boundaries_and_empty_messages_change_the_digest() {
    let d = digest_init();
    let split = digest_step(&digest_step(&d, b"hello "), b"world");
    let joined = digest_step(&d, b"hello world");
    let with_empty = digest_step(&digest_step(&digest_step(&d, b"hello "), b""), b"world");
    assert!(split != joined && split != with_empty && joined != with_empty);
    assert_ne!(digest_step(&d, b""), d);
}
