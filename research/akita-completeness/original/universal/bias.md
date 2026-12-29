# Actual low-energy conditional means with just one free marginal per cohort

Fix any request, ordinary point and passing root proposal before setup. A cohort consists of the 128 physical L2 response cells at p=(448+128a+l) mod 1024 for 0≤l<128. Use universal/marginal.md for any t<109 with the full active T₁ product marginal, in its cohort a=t mod 8. The joint exceptional mass below is <2⁻¹⁴⁸ over all these tests. No other X₂ entries need to survive the comparison. Use the true integer response extended periodically, averaged only over the prospective L2 masks at fixed X₂, and write this average as E₂. Then in every cohort with at least one such t,

    RMS_p (E₂ Dₚ−4816) ≤ 56.

Together with universalmean.md, if all eight cohorts have one such product each,

    RMS_j (E₂ Yⱼ−19200)₊ ≤ 526.

Indeed Dₚ and Dₚ₊₅₁₂ enter the same physical column and the RMS of their centered sum over columns is at most twice the RMS on all 1024 cells. Each middle pair has mean at most 9982 pointwise so the result follows from 9982+9632−19200+2·56=526. The positive weighted quadratic correction on the conditional means is at most 60·526²/10⁹<.016602. This is a bound on the bias alone. It does not imply an upper bound on the mean of the positive quadratic correction.

## A signed support coefficient

One Fourier mode h modulo 16 at a fixed output rotation of a given cell has modulus bounded by the single T₁ row characteristic modulus, dropping all other mask rows at fixed X₂ by independence. This works also on the wrapping cohort where the chosen product changes its mask row. For one colex cylinder with k optional draws on n positions discard the forced factors. Write cᵢ=cos(2πh vᵢ/16) with vᵢ the corresponding rotated packed input. The characteristic modulus is bounded by

    |[z^k] ∏ (1+cᵢz)| / binom(n,k).

If |Σ cᵢ|≤nw, pad by one zero for n odd and let N be the new even length and b=N/2. For any r>0 an upper bound on this modulus is

    Σ_{0≤2j≤b} binom(b,2j) binom(2j,j) (rw)^{2j}(1+r²)^{b−2j} / (binom(n,k)r^k).

Indeed on the circle of radius r the arithmetic-geometric inequality on the squared factor moduli bounds the integrand in Cauchy's coefficient formula by (1+2r c̄ cos θ+r²)^b, with c̄ the padded mean. Integrate explicitly, leaving nonnegative coefficients on even powers of c̄. The checker uses r=.42−.08w and also the trivial bound one. No absolute values on individual cosines are needed.

## Order statistics over the actual product

On the full radix-16 grid the 128 packed cells of one T₁ product use independent digits, even among planes from the same field words. For each rotation, each cylinder among the first four and h=1,…,8, control the j-th largest |Σ cᵢ|/n among these cells at j=1,2,3,4,8,16. Under the grid, each complete pair of coefficients is uniform modulo 16 on the same-parity pairs by the determinant-two packing. One coefficient alone is uniform. Distinct blocks are independent.

For t>0 let A be the mean of exp(t cos(2πhx/16)) on a uniform digit, and B the mean of the squares of its two parity-restricted means. B≥A², so the mgf of Σ cᵢ is at most A^(n−96)B^48. Both signs give the same bound by adding an offset that reverses the cosine in both coordinates and preserves parity equality. This bound depends only on the 2-part of h by multiplication by odd units. The checker picks w up to one with

    binom(128,j) (2 exp(−ntw) A^(n−96) B^48)^j ≤ 2⁻¹⁷⁰,

using the trivial w=1 when necessary. This suffices by a union over j-element subsets on that grid. Apply field density (2³²/q)^2048≤1.01 and a union over 109 products, 128 rotations, eight frequencies, four cylinders and six j values. Including the marginal exception costs <2⁻¹⁴⁸. All estimates precede any other restrictions.

On the complementary event use each order bound up to the rank before the next listed j, and the last bound through rank 128. This bounds the RMS of the cylinder characteristic modulus by grade in lowbias.py. Take the remaining cylinders at one. Use the RMS triangle inequality first on cylinder masses, then on absolute Fourier coefficients of the centered squared digit, then on the 128 rotation weights summing to 224. This yields the result. Run lowbias.py with original/l3 on PYTHONPATH. The checker uses exp_up on one sixteenth of the negative exponent followed by the exact sixteenth power. All control inequalities use rational arithmetic.
