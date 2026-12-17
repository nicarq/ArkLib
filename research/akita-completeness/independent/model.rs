use std::{
    collections::BTreeMap,
    io::{self, Read},
};
const P: i64 = 4294967197;
type Table = BTreeMap<usize, i64>;

#[derive(Debug)]
pub enum AkitaError {
    InvalidSize { expected: usize, actual: usize },
    InvalidInput(String),
    Internal(String),
}
pub struct SubfieldParams<const D: usize, const K: usize>;
impl<const D: usize, const K: usize> SubfieldParams<D, K> {
    fn new() -> Result<Self, AkitaError> {
        assert_eq!((D, K), (128, 4));
        Ok(Self)
    }
}
include!("tensor.rs");

fn nonzero(x: i64) -> i64 {
    (x + P / 2).rem_euclid(P) - P / 2
}
fn put(m: &mut Table, i: usize, x: i64) {
    if x != 0 {
        assert!(m.insert(i, x).is_none());
    }
}
fn add(m: &mut Table, i: usize, x: i64) {
    *m.entry(i).or_insert(0) += x;
}
fn planes(out: &mut Table, k: usize, step: usize, b: i64, n: usize, z: i64) {
    let mut x = nonzero(z);
    for j in 0..n {
        let r = (x + b / 2).rem_euclid(b) - b / 2;
        x = (x - r) / b;
        put(out, k + j * step, r);
    }
    assert_eq!(x, 0);
}
fn poly(val: &Table, d: usize, j: usize) -> impl Iterator<Item = (usize, i64)> + '_ {
    val.range(j * d..(j + 1) * d)
        .map(move |(&k, &x)| (k - d * j, x))
}
fn shift(out: &mut Table, d: usize, j: usize, k: usize, x: i64) {
    assert!(k < 2 * d);
    add(out, j * d + k % d, if k >= d { -x } else { x });
}
fn main() {
    let mut input = String::new();
    io::stdin().read_to_string(&mut input).unwrap();
    let mut it = input
        .split_ascii_whitespace()
        .map(|x| x.parse::<usize>().unwrap());
    let mut s = Table::new();
    let mut data = Table::new();
    let mut read = || it.next().unwrap();
    for _ in 0..read() {
        let address = read();
        let x = read() as i64;
        assert!(address < 5242880 && x > 0 && x < P);
        put(&mut s, address, x);
    }
    for _ in 0..read() {
        let j = read();
        let x = read();
        let y = read() as i64;
        assert!(j < 1024 && x < 512 && y >= 0 && y < P);
        planes(&mut data, (j * 512 + x) * 5 * 2048, 2048, 128, 5, y)
    }
    let mut observed = std::collections::BTreeSet::new();
    for h in 0..4 {
        let (
            d,
            blocks,
            cols,
            n_a,
            db,
            n_b,
            cols_b,
            slices,
            logb,
            depth,
            n_z,
            car,
            width,
            chunk,
            live,
            output,
        ) = (
            read(),
            read(),
            read(),
            read(),
            read(),
            read(),
            read(),
            read(),
            read(),
            read(),
            read(),
            read(),
            read(),
            read(),
            read(),
            read(),
        );
        let radix = 1i64 << logb;
        let challenges: Vec<_> = (0..blocks)
            .map(|_| {
                let mut v = vec![];
                let mut cnt = [0usize; 3];
                for i in 0..car {
                    let w = read() as i64 - 2;
                    cnt[w.unsigned_abs() as usize] += 1;
                    if w != 0 {
                        v.push((i * (d / car), w));
                    }
                }
                assert_eq!((cnt[1], cnt[2]), (31, if h == 0 { 10 } else { 0 }));
                v
            })
            .collect();
        if h == 3 {
            let mut source = vec![0u8; live];
            for (&address, &v) in &data {
                source[address] = i8::try_from(v).unwrap() as u8;
            }
            std::fs::write("source.bin", source).unwrap();
        }
        let mut t = Table::new();
        let mut z = Table::new();
        for (&address, &v) in &data {
            let (block, j, u) = (address / (d * cols), address / d % cols, address % d);
            assert!(address < live && j >= if h == 0 { 5 } else { 1 });
            for &(k, w) in &challenges[block] {
                shift(&mut z, d, j, k + u, w * v)
            }
            for r in 0..n_a {
                if h < 3 {
                    let first = (r * cols + j) * (d / 128);
                    observed.extend(first..first + d / 128);
                }
                for (k, w) in poly(&s, d, r * cols + j) {
                    shift(&mut t, d, block * n_a + r, k + u, w * v);
                }
            }
        }
        z.retain(|_, x| *x != 0);
        t.retain(|_, x| *x != 0);
        let mut next = Table::new();
        let mut relation = Table::new();
        for (&p, &x) in &z {
            let (col, u) = (p / d, p % d);
            assert_eq!(x, nonzero(x));
            planes(&mut next, col * n_z * d + u, d, radix, n_z, x);
            if h < 2 {
                for (k, a) in poly(&s, d, col) {
                    add(&mut relation, k + u, a * x)
                }
            }
        }
        let t0 = cols * n_z * d + blocks * width * depth;
        let mut t_digits = Table::new();
        for (&p, &v) in &t {
            let block = p / (d * n_a);
            if h < 2 {
                for &(k, w) in &challenges[block] {
                    add(&mut relation, k + p % d, -w * nonzero(v));
                }
            }
            planes(
                &mut t_digits,
                (p / db) * depth * db + p % db,
                db,
                radix,
                depth,
                v,
            );
        }
        assert!(relation.values().all(|&v| v == 0));
        let mut outer = Table::new();
        for (&p, &v) in &t_digits {
            let b = p / (d * n_a * depth);
            let sl = (0..slices)
                .rev()
                .find(|k| k * blocks / slices <= b)
                .unwrap();
            let col = p / db - (sl * blocks / slices) * n_a * (d / db) * depth;
            assert!(col < cols_b);
            for r in 0..n_b {
                if h < 3 {
                    let first = (r * cols_b + col) * (db / 128);
                    observed.extend(first..first + db / 128);
                }
                for (k, a) in poly(&s, db, r * cols_b + col) {
                    if h < 3 {
                        panic!("earlier B digit overlaps a nonzero column");
                    }
                    shift(&mut outer, db, n_b * sl + r, k + p % db, a * v);
                }
            }
            put(&mut next, t0 + p, v);
        }
        let n_main = t0 + blocks * n_a * d * depth;
        assert!(n_main <= output && next.keys().all(|&k| k < n_main));
        println!(
            "L{h} input {} z {} t {} digits {} t-start {} main {} suffix {} nonzero-B {}",
            data.len(),
            z.len(),
            t.len(),
            next.len(),
            t0,
            n_main,
            output - n_main,
            outer.values().filter(|&a| nonzero(*a) != 0).count()
        );
        if h < 3 {
            assert!(outer.is_empty());
        }
        if h > 0 {
            let mut raw = vec![0i8; n_main];
            for (&k, &v) in &next {
                raw[k] = i8::try_from(v).unwrap();
            }
            let packed = pack_tensor_base_lift_i8_digits::<128>(raw.into_iter(), 4, 4).unwrap();
            assert_eq!(packed.len(), n_main);
            data = packed
                .iter()
                .enumerate()
                .filter(|(_, v)| **v != 0)
                .map(|(k, &v)| (k, i64::from(v)))
                .collect();
        } else {
            data = next
        }
        assert_eq!(chunk, 1);
        if h == 3 {
            assert_eq!(n_main, 1780 * 128);
            assert_eq!(output - n_main, 192 * 128);
        }
    }
    std::fs::write(
        "observed.txt",
        observed.iter().map(usize::to_string).collect::<Vec<_>>().join(" "),
    )
    .unwrap();
    let mut state = vec![0i16; 1780 * 128];
    for (i, x) in data {
        state[i] = i16::try_from(x).unwrap();
    }
    std::fs::write(
        "known.bin",
        state
            .iter()
            .flat_map(|v| v.to_le_bytes())
            .collect::<Vec<_>>(),
    )
    .unwrap();
    let a = |i: usize, j: usize| state[i * 256 * 128 + j] as i64;
    for i in 0..7 {
        for k in 0..=i {
            let mut corr = [0i64; 128];
            for p in 0..244 {
                let u = p * 128;
                for shift in 0..128 {
                    for r in 0..128 {
                        let s = r + shift;
                        corr[shift] +=
                            a(i, u + s % 128) * a(k, u + r) * (if s >= 128 { -1 } else { 1 });
                    }
                }
            }
            let v: i128 = corr[usize::from(i == k)..]
                .iter()
                .map(|&t| 128 * i128::from(t).pow(2))
                .sum();
            println!("pair {i} {k} {} {v}", corr[0]);
        }
    }
    assert!(it.next().is_none());
}
