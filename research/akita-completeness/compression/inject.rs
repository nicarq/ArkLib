if h == 2 {
            assert_eq!(n_main, 5712 * 128);
            assert_eq!(output, 5904 * 128);
            let to_digits = |input: &Table, count: usize| -> Vec<i64> {
                let mut result = vec![0; count*32];
                for i in 0..count {
                    let value = (-input.get(&i).copied().unwrap_or(0)).rem_euclid(P);
                    for bit in 0..32 {
                        result[bit*count+i] = -((value >> bit) & 1);
                    }
                }
                result
            };
            let step = |values: &[i64], dim: usize| -> Table {
                let mut v = Table::new();
                for (idx, x) in values.iter().enumerate() {
                    if *x != 0 {
                        for (j,w) in poly(&s, dim, idx / dim) {
                            shift(&mut v, dim, 0, j + idx % dim, x * w);
                        }
                    }
                }
                v
            };
            let first = to_digits(&outer, 256);
            let intermediate = step(&first, 128);
            let second = to_digits(&intermediate, 128);
            let final_image = step(&second, 64);
            for (idx, x) in first.iter().enumerate() {
                put(&mut next, n_main+idx, *x);
            }
            for (idx, x) in second.iter().enumerate() {
                put(&mut next, n_main+16384+idx, *x);
            }
            let mut check = Vec::new();
            for (values,count) in [(&outer,256),(&intermediate,128),(&final_image,64)] {
                for i in 0..count {
                    check.push(values.get(&i).copied().unwrap_or(0).rem_euclid(P).to_string());
                }
            }
            std::fs::write("chain.txt", check.join(" ")).unwrap();
        }
        let n_main = if h == 2 { output } else { n_main };
