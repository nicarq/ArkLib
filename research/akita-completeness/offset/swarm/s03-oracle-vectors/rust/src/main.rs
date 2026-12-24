use offset_oracle::keccak::sha3_256;
use offset_oracle::{
    digest_init, digest_step, site_tag, stream, t_dig, t_off, window_offsets, zq_draw, zq_offsets,
    Digest, CHUNK, Q,
};

const MESSAGE_LENGTHS: [usize; 16] = [
    0, 1, 7, 8, 9, 32, 63, 64, 65, 71, 72, 135, 136, 137, 272, 4096,
];
const XOF_SITES: [(u32, u32, u32); 6] = [
    (0, 5, 0),
    (1, 2, 0),
    (2, 1, 0),
    (5, 7, 0),
    (3, 3, 1),
    (u32::MAX, u32::MAX, u32::MAX),
];
const XOF_CHUNKS: [u32; 4] = [0, 1, 63, u32::MAX];
const RESPONSE_SITES: [(u32, usize); 4] = [(2, 131072), (3, 65536), (4, 32768), (5, 16384)];
const SHORT_LENGTHS: [usize; 5] = [0, 1, 4095, 4096, 4097];
const ZQ_SITES: [(u32, u32, usize); 25] = [
    (0, 5, 262144),
    (0, 6, 256),
    (0, 7, 128),
    (1, 2, 225280),
    (1, 3, 1024),
    (1, 4, 128),
    (1, 5, 56320),
    (1, 6, 256),
    (1, 7, 128),
    (2, 2, 38400),
    (2, 3, 256),
    (2, 4, 128),
    (2, 5, 3840),
    (2, 6, 256),
    (2, 7, 128),
    (3, 2, 12288),
    (3, 3, 256),
    (3, 4, 128),
    (3, 5, 1536),
    (3, 6, 256),
    (3, 7, 128),
    (4, 2, 7168),
    (4, 5, 1024),
    (5, 2, 7168),
    (5, 5, 896),
];
const TOY_MODULI: [u32; 3] = [2147483647, 97, 1];

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn csv<V: ToString>(values: &[V]) -> String {
    let items: Vec<String> = values.iter().map(ToString::to_string).collect();
    items.join(",")
}

fn sha_i32(values: &[i32]) -> String {
    let bytes: Vec<u8> = values.iter().flat_map(|v| v.to_le_bytes()).collect();
    hex(&sha3_256(&bytes))
}

fn sha_u32(values: &[u32]) -> String {
    let bytes: Vec<u8> = values.iter().flat_map(|v| v.to_le_bytes()).collect();
    hex(&sha3_256(&bytes))
}

fn message(k: usize) -> Vec<u8> {
    (0..MESSAGE_LENGTHS[k])
        .map(|t| (31 * k + 7 * t + 1) as u8)
        .collect()
}

fn core_cases() -> Vec<Vec<u32>> {
    let m = u32::MAX;
    vec![
        vec![Q - 1],
        vec![0],
        vec![Q, 5],
        vec![m; 8],
        (0..8).map(|k| Q + k).collect(),
        [vec![Q; 7], vec![0]].concat(),
        [vec![m; 7], vec![Q + 50]].concat(),
        [vec![m; 7], vec![Q - 1]].concat(),
        [vec![Q; 8], vec![5]].concat(),
        [vec![m; 16], vec![Q; 3], vec![17]].concat(),
    ]
}

fn print_zq(label: &str, key: &Digest, level: u32, object: u32, n: usize, q: u32) {
    let site = zq_offsets(key, &site_tag(level, object, 0), n, q);
    println!(
        "{label} = first:{} last:{} words:{} rejects:{} fallbacks:{} sha3:{}",
        csv(&site.values[..4]),
        csv(&site.values[n - 2..]),
        site.words,
        site.rejected,
        site.fallbacks,
        sha_u32(&site.values)
    );
}

fn main() {
    println!("tag.dig = {}", hex(&t_dig()));
    println!("tag.off = {}", hex(&t_off()));
    let key_a = digest_init();
    println!("dig.0 = {}", hex(&key_a));
    let mut key_b = key_a;
    for k in 0..MESSAGE_LENGTHS.len() {
        key_b = digest_step(&key_b, &message(k));
        println!("dig.{} = {}", k + 1, hex(&key_b));
    }
    let keys = [("A", key_a), ("B", key_b)];

    for (name, key) in &keys {
        for (level, object, group) in XOF_SITES {
            for j in XOF_CHUNKS {
                let mut bytes = stream(key, &site_tag(level, object, group), j);
                let head: Vec<u8> = (0..48).map(|_| bytes.next_byte()).collect();
                bytes.skip(131040 - 48);
                let tail: Vec<u8> = (0..32).map(|_| bytes.next_byte()).collect();
                println!("xof.{name}.{level}.{object}.{group}.{j}.head = {}", hex(&head));
                println!("xof.{name}.{level}.{object}.{group}.{j}.at131040 = {}", hex(&tail));
            }
        }
    }

    for (name, key) in &keys {
        for (level, n) in RESPONSE_SITES {
            let o = window_offsets(key, level, 0, n).expect("levels 2 to 5 have a window");
            println!(
                "win.{name}.{level}.{n} = first:{} last:{} sha3:{}",
                csv(&o[..12]),
                csv(&o[n - 4..]),
                sha_i32(&o)
            );
        }
    }
    for n in SHORT_LENGTHS {
        let o = window_offsets(&key_b, 4, 3, n).expect("level 4 has a window");
        println!("win.B.4g3.{n} = sha3:{}", sha_i32(&o));
    }

    for (level, object, n) in ZQ_SITES {
        print_zq(&format!("zq.B.{level}.{object}.{n}"), &key_b, level, object, n, Q);
    }

    let tag = site_tag(0, 5, 0);
    let mut chunk = 0u32;
    let (values, words, element, rejected_word) = loop {
        let mut source = stream(&key_b, &tag, chunk);
        let mut values = Vec::with_capacity(CHUNK);
        let mut words = 0;
        let mut hit = None;
        for element in 0..CHUNK {
            let mut first_word = None;
            let draw = zq_draw(
                || {
                    let word = source.next_word();
                    first_word.get_or_insert(word);
                    word
                },
                Q,
            );
            if draw.rejected > 0 && hit.is_none() {
                hit = Some((element, first_word.unwrap_or_default()));
            }
            values.push(draw.value);
            words += draw.words;
        }
        if let Some((element, word)) = hit {
            break (values, words, element, word);
        }
        chunk += 1;
    };
    println!(
        "hunt.B.0.5.0 = chunk:{chunk} element:{element} rejected_word:{rejected_word} around:{} last:{} words:{words} sha3:{}",
        csv(&values[element - 1..element + 2]),
        values[CHUNK - 1],
        sha_u32(&values)
    );

    for (k, case) in core_cases().iter().enumerate() {
        let mut position = 0;
        let mut out = Vec::new();
        while position < case.len() {
            let draw = zq_draw(
                || {
                    let word = case.get(position).copied().unwrap_or(0);
                    position += 1;
                    word
                },
                Q,
            );
            out.push(format!("{}/{}/{}", draw.value, draw.words, u8::from(draw.fell_back)));
        }
        println!("core.{k} = {}", out.join(" "));
    }

    for q in TOY_MODULI {
        print_zq(&format!("toy.B.0.5.0.q{q}.5000"), &key_b, 0, 5, 5000, q);
    }
}
