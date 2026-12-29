from pathlib import Path

p = Path("rust-old/crates/akita-pcs/examples/measure_opening.rs")
s = p.read_text()
s = (
    s[: s.index("    let evaluations: Vec<F>")]
    + """    let atoms: [(usize,u64);10]=[(0,1),(1,MODULUS-1),(31,64),(32,MODULUS-64),(1023,MODULUS/2),
        (2048,MODULUS/2+1),(123456789,5),(1073741823,MODULUS-71),(327*1048576+417,129),(1010*1048576+271828,777)];
    let mut evaluations=vec![F::from_u128_reduced(0);1usize<<nv];
    let point:Vec<E>=(0..nv).map(|j| E::from_base_fn(|i| F::from_u128_reduced(((1+j*9+i*3) as u128).pow(5)))).collect();
    let mut evaluation=E::lift_base(F::from_u128_reduced(0));
    for (j,x) in atoms{
        evaluations[j]=F::from_u128_reduced(u128::from(x));
        let mut term=E::lift_base(evaluations[j]);
        for (i,&p) in point.iter().enumerate(){
            term*=if (j>>i)&1==1 {p} else {E::lift_base(F::from_u128_reduced(1))-p};
        }
        evaluation+=term;
    }
    let base_point:Vec<F> = point.iter().flat_map(|x|(0..4).map(move |j|x.base_coefficient(j))).collect();
"""
    + s[s.index("    let polynomial = DensePoly") :]
)
s = s.replace("    let mut rng = SplitMix(seed);", "")
s = s[: s.index("struct SplitMix")] + s[s.index("fn env_or") :]
p.write_text(s)
