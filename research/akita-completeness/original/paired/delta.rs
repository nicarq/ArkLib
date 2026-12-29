use std::{env, fs};
fn main() {
    let args: Vec<String> = env::args().collect();
    let a = fs::read(&args[1]).unwrap();
    let b = fs::read(&args[2]).unwrap();
    let n = if args[1].ends_with("i8") { 1 } else { 4 };
    assert_eq!(a.len(), b.len());
    assert_eq!(a.len() % n, 0);
    let scalar = |bytes: &[u8]| {
        if n == 1 {
            i64::from(bytes[0] as i8)
        } else {
            i64::from(i32::from_le_bytes(bytes.try_into().unwrap()))
        }
    };
    let (mut diff, mut old, mut new, mut change, mut max, mut lo, mut hi) =
        (0i64, 0i64, 0i64, 0i64, 0i64, 0i64, 0i64);
    for (x, y) in a.chunks_exact(n).zip(b.chunks_exact(n)) {
        let (x, y) = (scalar(x), scalar(y));
        old += x * x;
        new += y * y;
        diff += i64::from(x != y);
        change += (x - y) * (x - y);
        max = max.max((x - y).abs());
        lo = lo.max(x.abs());
        hi = hi.max(y.abs());
    }
    println!(
        "{} {diff} {old} {new} {} {change} {max} {lo} {hi}",
        a.len() / n,
        new - old
    )
}
