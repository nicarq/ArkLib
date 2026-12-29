# Charging the selected L5 response in terminal source energy

Use the unchanged ideal coefficient experiment in original/Challenge.lean. All probabilities below are joint events starting at the original input, not probabilities conditioned on reaching the indicated history. No auxiliary setup or independent replacement of the selected response occurs. The new premise is a rank test **before** revealing T4. A version with a rank payment is given below.

## Result without a terminal opening assumption

Use the affine measurement tree of original/images.md. After reaching X4, fix the point used for its opening and its actual first-passing mask, stopping if none. Stop the setup measurements just before T4, the 56 polynomials of inner images of X4. At this point the 512 Z4 cells and 48 O4 cells of X5 are fixed, while T4 is an affine function of the shared setup. Let d₄ be 7168 minus its rank on this leaf's remaining setup directions.

After T4 is revealed, X5 is fixed, since this fold has no suffix. Use the image correction C₅ of original/images.md on the 56 T5 images of X5. Thus C₅ is the sum of weights times (digit energy −1709) over the omitted T5 field words. Write R for the terminal source contribution of the actual selected L5 response, T for the contribution of T5 and O for the L5 opening contribution. The terminal source energy equals R+T+O.

On the event of reaching terminal with d₄=0, the following bounds hold. The added requirement on L5 admission in the first line can be certified by original/uniform/uniform.md and a sufficient range test.

| Event restriction | Threshold H for R+T−C₅ | Joint upper probability of ≥H | Remaining for O+C₅ at 36,624,205 |
|---|---:|---:|---:|
| L5 one-trial admission ≥1/40 | 33,800,000 | exp(−96) | 2,824,205 |
| none | 33,840,000 | exp(−96) | 2,784,205 |

Either bound holds at any rank by adding d₄ log(4294967197)/s to H with s=.000112. This follows from the density ratio of a rank-deficient affine image relative to the full field, taken separately on each leaf. This general version is expensive. The correction C₅, by contrast, charges lost rank using actual observed centered digit energies and has no multiplicative density penalty. No frequency estimate for low rank is implicit here.

## Price of first success and T5

For a fixed X5 and any nonnegative integrand of the chosen mask, its subprobability average on first success is the one-trial average restricted to pass, multiplied by Σ_{j=0}^{4095}(1−p)ʲ, where p is the actual trial admission at X5. This is bounded by 4096, or by 40 on the stated class. The trial can be presampled independently of T4. Treat pool failure as zero, then fix any resulting seven masks. Only weight 31, unit signs and operator norm squared ≤339/2 are needed. The last follows from StockSampler.accepted and the certified cosine table error: adding 31 units to each projected magnitude covers all rounding error. In particular this argument never conditions on a tilted or independently resampled set of successful masks.

Integrate T5 conditionally first, as its multiplier X5 is fixed and acceptance uses no T5 image. The other setup measurements prior to T4 and all actual earlier decisions remain in force. With Φ(u) the average of exp(u x²) on x=−32,…,31, Ψ(u) the average of exp(u x) on 0,1,1,4, put F(u)=Φ(u)^5 Ψ(u). The corrected T5 factor at tilt s is at most
```
ρ^(128·56) [F(s)^32 F(2s)^96]^56,    ρ=2³²/(2³²−99).
```
This is exactly the grid comparison with omitted centered coordinates in original/images.md. It holds pointwise on the setup leaf after T4. All other factors in this calculation are now functions of T4, earlier fixed data, and independent mask and point coins. Before integrating T4, remove the class indicator after applying the retry bound. This costs ρ^(128·56) to replace T4 by the full two-to-the-32 grid under the rank condition. If the rank fails, the additional factor is the field size to the deficiency. Both are one-way upper bounds for nonnegative integrals.

## The response weight and the carry

Write z for the integer L5 response, r its balanced residue modulo 64 in [−32,31] and u=(z−r)/64. On a pass these are the two balanced digits because every z lies in [−2080,2015]. Packing multiplies each logical square by wᵢ=1 when 4 divides i and 2 otherwise. Put L=Σ wᵢ rᵢ² and A=Σ_{4|i} zᵢ². Then for h=1/16, S=1457283367,
```
R=Σ wᵢ(rᵢ²+uᵢ²)
 ≤ (1+(1+1/h)/4096)L + (1+h)(2S−A)/4096.
```
Indeed weighted z-energy is twice the unweighted energy minus A. This implication uses the actual cap only before dropping the pass indicator. The right side defines an exponential majorant on every proposal, including failing proposals. Set k=1/40, t=s(1+(1+1/h)/4096)/(1−k), ℓ=s(1+h)/(4096k). For any prospective nonnegative opening charge g, Hölder gives
```
E[1_pass g exp(sR)] ≤ exp(2s(1+h)S/4096)
                    (E[g exp(tL)])^(1−k) (E[g exp(−ℓ A)])^k.
```
Take g=1 for the table. A simpler bound drops A and uses k=0. No conditional independence of L and A is used.

## Low digits under the T4 projection

The 56 T4 groups occupy cells 560,…,895 of X5, six cells per group. The first five planes at each logical coefficient are independent uniform digits in [−32,31] on the comparison grid. Given these digits, with r₀ their integer radix-64 sum, the high digit is uniform on {−2,−1,0,1} for r₀≥0 or {−1,0,1,2} for r₀<0. High digits are not independent of preceding digits. The proof respects this dependence.

Use order j=4,…,127,0,…,3 on the 128 output columns. Choose the digit cell i=640+j unless j≡3 mod 6, when i=768+j. Each chosen plane is low. Except for j=3, the associated high plane occurs strictly later in this order. For j=3, i=771 has digit number 1 in its group, and the high cell is 775. Digits 2,3,4 in this group are never donors. If any of these three is nonzero, their most significant nonzero value determines the sign of r₀. Otherwise majorize the conditional high law by mass 1/4 on each of the five possible lifts. Normalizing this joint majorant costs precisely
```
D=(1+1/(4·64³))^128.
```
It changes the distribution of the three nondisclosed upper digits, which can now be fixed, and makes the high independent of the donor. Low donor laws remain unchanged. All other high cells may be generated by independent four-valued lift choices plus the prescribed sign rule when needed. Reveal nondonors first and use the independent chosen cells in the given column order. Every current response column is a fixed translation plus one packed donor times its fixed challenge polynomial.

Over ℤ/64, multiplication by that polynomial is invertible. Modulo two, X^128+1=(X+1)^128 and the polynomial evaluates to 1 at X=1. Its multiplication determinant is thus odd. Packing has 32 singletons and 48 sum/difference pairs, giving image containing the even vectors, and parity image of dimension 80. Consequently, conditional on parity, the 128 low digits are independent and uniform within their parity classes. Their parity vector is uniform on an affine 80-dimensional binary subspace. Each coordinate is individually balanced: a row of the negacyclic mask has odd weight and cannot annihilate all 32 singletons and all 48 paired directions.

For u=t,2t write Φ₀,Φ₁ for the two parity means. Then |Φ₀−Φ₁|/(Φ₀+Φ₁)≤η=1/5000 for all tilts used by sharper.py and split.py. Expand each conditional factor as Φ(u) times one plus a signed parity character of magnitude ≤η. Only dual words of that binary subspace survive. The dual has 48 information positions and no word of weight one. A word of projected weight one therefore costs at most η². All others cost at most η to their projected weight. This proves the per-column estimate
```
B=Φ(t)^32 Φ(2t)^96 · ((1+η)^48−48η+48η²).
```
Successive conditional expectation from the last column gives E exp(tL)≤D B^128. In particular neither independence of the 128 parity bits nor any random choice of mask beyond the actual sampler is required.

## Negative quadratic moment

This factor can use a different integration order for the same T4 law. Freeze all of group 770,…,775 and otherwise reveal all low cells in the column order above. Every nonfrozen high plane then depends only on earlier low cells. Let m be the number of unfrozen low cells in the current column. Among the 128 columns, the counts at m=0,1,2,3 are 1,19,68,40. Restrict the current response to the 32 scalars numbered 0 modulo 4. It takes the form a+Mξ, with independent uniform low digits ξ, and m concatenated blocks Mᵢ=R₀ Cᵢ P for restriction R₀, challenge multiplication Cᵢ and packing P.

The identity PPᵀ=diag(1 on 32 singletons, 2 on 96 paired outputs) gives tr(MᵢMᵢᵀ)=31·56=1736. For each shift of the mask, exactly 8 of the 32 restricted positions are singletons after undoing the shift, because the singleton indices are 0,…,15 and 64,…,79. Every column of Mᵢ has squared norm ≤124 by the triangle inequality. The corresponding full column is one shifted mask or a sum/difference of two shifted masks and the shifts need not be orthogonal. Also ‖Mᵢ‖²_op≤339 by the rounded filter. Thus tr(MMᵀ)=1736m and ‖MMᵀ‖_op≤339m.

Let G be standard Gaussian on 32 real coordinates. The Gaussian characteristic function gives
```
E exp(−ℓ‖a+Mξ‖²) ≤ E_G ∏ᵢ |E exp(i√(2ℓ)(MᵀG)ᵢ ξᵢ)|.
```
This uses the triangle inequality to discard the phase due to a. The absolute characteristic function of a uniform 64-digit variable is ∏_{b=0}^5 |cos(2ᵇ x/2)|. For |x|≤π/32 this is ≤exp(−τx²/2) with τ=4095/12, by cos u≤exp(−u²/2) on |u|≤π/2. The union of exceptions among the 128m Gaussian arguments costs at most 256m exp(−(π/32)²/(4ℓ·124)). Integrating the Gaussian quadratic over the entire space on the upper side gives det(I+2ℓτMMᵀ)^−1/2. For m>0 the chord lower bound on log(1+2ℓτx) for 0≤x≤339m and the trace identity give the per-column bound
```
J(m)=(1+2ℓτ·339m)^−5/2 + 256m exp(−(3.14/32)²/(4ℓ·124)),
```
using 1736/(2·339)>5/2. Use J(0)=1. Multiply over columns by successive conditioning. This has no Gaussian assumption on setup, digits or masks.

## Reserving independent T4 groups for the L5 opening

The following are sufficient interfaces for an additional opening estimate. They do not themselves prove such a bound. Work on the full T4 grid. Write E_targ for a nonnegative charge g depending on a single target row of X5, on earlier data and on independent opening coins. The row includes a reserved face of complete T4 groups, with cell intervals as follows (right endpoints excluded).

| Row | Main face | Earlier face | Earlier split j |
|---|---|---|---:|
| 4 | [578,638) | [560,578) | 48 |
| 5 | [704,764) | [686,704) | 46 |
| 6 | [836,896) | [812,836) | 44 |

Suppose the average of g over the reserved face and independent coins is ≤G uniformly in the remaining row translations and earlier data, including translations produced by the high-cell envelope. Then the two integrals involving g in the Hölder bound above are at most G times their respective response factors computed by split.py. This is stronger than reserving a face but allowing g to depend only on that face. It uses the following exposure order.

Use split j=64 for the main face. Use the listed earlier split for the other face. For row 4 retain the order 4,…,127,0,…,3. For rows 5 and 6 use order 0,…,127. Late columns are the selected split through the end of this order. All face coordinates are late. Before charging the late columns one may reveal every earlier donor, hold the face uniform, and fix all other terms of the target row. The late estimates below are uniform in those fixed values, including the face itself. Integrate the face and independent coins against g after charging the late columns and before charging early ones. Earlier response coordinates involve no face data, since the face consists of complete groups lying only in late columns. In the low comparison no earlier translation depends on an unrevealed later donor after the stated high-cell corrections. In the Laplace comparison every low cell with a high-cell dependence preceding it is frozen. These two comparisons can use different orders, as they bound distinct integrals.

For low residues use the following assignments checked in split.py.
* Row 4 uses the original assignments, including the single high replacement of factor D.
* For rows 5 and 6 use the original assignments early except j=2 takes row 6. Late, use row 4 whenever j≥48 and j≢5 modulo 6. Otherwise take the other row from 5 and 6. For the earlier row 6 face, column j=45 has no such low donor. Charge that one by exp(224·1024t), without revealing a selected donor there.
* Cells 638,639 used as late donors can affect high cell 643. Since cell 642 (plane 4) is never a donor, charge (1+1/256)^128 by using the five possible high lifts exactly when plane 4 is zero. For row 6 there is one additional exception at cell 765. Planes 2,3,4 in that group are nondonors so the same argument as for 771 costs D. The affected high translations require uniformity of the assumed opening estimate. The charges affect no reserved group.

For the Laplace step use every low cell other than late target-row cells and those with a preceding high. In particular no late donor can affect a target translation via a cross-row high: such crossings occur only from row 4 to 5 or 5 to 6 in the natural order, where the high is earlier, and neither can affect target row 4 under its rotated order. The column counts are printed by split.py.

For example, after taking expectation over a shared opening point, Hölder across the three target rows can bound the joint integral by the geometric mean of the three single-row integrals with the respective opening factors cubed, **keeping the full response tilt in each integral**. This needs the corresponding estimate for each cubed factor. Any other opening terms, including rows 0 to 3, still have to be charged. There is no conclusion that different rows of the opening are independent.

## Numerical checks

Run `python3 -B terminal.py`, `python3 -B sharper.py`, `python3 -B split.py`. The scripts share only local modules and the Python standard library. The first gives the simpler comparison with the larger parity mean and no quadratic compensation. The second proves the initial table and the third verifies the split costs. Exponentials use the degree-20 positive series plus a second copy of the last term for an upper bound at argument at most 1. For lower bounds divide by a power of two to enter [0,1] and square rounded down. The parity checks allow 10^−24 absolute numerical error at input ≤1/4. Products are rounded upwards on a grid of 10^−220 and the final test is raised to power 40 for k=1/40. Only printed diagnostic logarithms use floating point.

As a reference charge for the entire opening, insert G_ref=ρ^(7·128)[F(s)^32 F(2s)^96]^7. The actual remaining charge must be justified separately. After including G_ref, 40 for selection, both image density charges and the terminal mean threshold H=36,624,205, split.py proves at most exp(−96−b) for the following b. The tilts shown are in millionths.

| Main face s | row 4 | row 5 | row 6 |
|---|---:|---:|---:|
| 102 | 7.22 | 6.72 | 6.68 |
| 103 | 7.35 | 6.85 | 6.81 |
| 104 | 7.45 | 6.96 | 6.92 |
| 108 | 7.70 | 7.20 | 7.16 |

At s=.000060 for the earlier faces, comparable exponents **including** the base cost are 81.57,81.07,71.89. These numbers are budgeting statements for separate opening comparisons, not standalone unconditional bounds on O.
