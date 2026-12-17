use std::io::{self, Read};

type Row = [u128; 4];

fn add(x: Row, y: Row) -> Row {
    std::array::from_fn(|i| x[i] ^ y[i])
}

fn weight(v: Row) -> u32 {
    v.iter().map(|x| x.count_ones()).sum()
}

fn packed_transpose(x: u128) -> u128 {
    let mut y = 0;
    for j in 0..128 {
        let l = j % 64;
        let start = (j / 64) * 64 + l / 4;
        let d = 16 * (l % 4);
        let at = |t| (x >> t) & 1u128;
        let bit = if d == 0 {
            at(start)
        } else {
            at(start + d) ^ at((start + 128 - d) % 128)
        };
        y |= bit << j;
    }
    y
}

fn main() {
    let mut data = String::new();
    io::stdin().read_to_string(&mut data).unwrap();
    let columns: Vec<_> = data.split_whitespace().map(|s| s.parse::<usize>().unwrap()).collect();
    assert_eq!(columns.len(), 4 * 31);
    let mut a = [[0u128; 4]; 128];
    for (j,v) in a.iter_mut().enumerate() {
        for (b,u) in v.iter_mut().enumerate() {
            let mut x = 0u128;
            for &offset in &columns[31*b..31*(b+1)] {
                assert!(offset < 128);
                x ^= 1u128 << ((j + 128 - offset) % 128);
            }
            assert_eq!(x.count_ones(), 31);
            *u = packed_transpose(x);
        }
    }
    let mut hist = [[0u64; 513]; 4];
    for i in 0..128 {
        hist[0][weight(a[i]) as usize] += 1;
        for j in 0..i {
            let b = add(a[i], a[j]);
            hist[1][weight(b) as usize] += 1;
            for k in 0..j {
                let c = add(b, a[k]);
                hist[2][weight(c) as usize] += 1;
                for row in &a[..k] {
                    hist[3][weight(add(c, *row)) as usize] += 1;
                }
            }
        }
    }
    for h in hist {
        for (i,x) in h.iter().enumerate() {
            if *x != 0 { print!("{i} {x} "); }
        }
        println!();
    }
}
