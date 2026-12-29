# Comparing the last three T₅ rows with the setup prefix held

**Which hypothesis does this eliminate?** For every request replace the terminal condition C₅≤0 on all 56 products by a comparison on 15 exterior T₄ products and the centered correction on only the 32 Z₄-fed T₅ products. A second version drops both C₅ and d₄=0, using two further marginal laws and [the four-row rank](z4.md). It is compatible with a prefix determined by earlier readings in the sense that it never asks the prefix to vary when keeping that full record. None of the marginal laws is proved on arbitrary inputs. In particular the four-row rank does not imply the projected setup law.

Fix the original input and point before setup, using [Stock.Challenge](../Challenge.lean). Use a retained submeasure of reaching X₅ with fresh L5 point and proposals, as in [the terminal comparison](exterior.md). The same six marginal hypotheses apply on the preceding retained law of reaching X₄. One may remove further mass before the tests below. Keep the original unnormalized subprobabilities when bounding failure of a test on an earlier record. Charge all prior removals separately. Under either set of conditions below,

    Pr[reach X₆, E₆≥36,624,205] < 5 · 2⁻¹³⁴

on the retained law, with the original first-success rule. This is a written argument with arithmetic checked in [tail.py](tail.py).

## Conditions

Let U be the first 1024 degree-128 setup cells, as eight width-128 bands. Let Z be the first 512 cells of X₅, the packed low and high digits of the selected Z₄, and O its 48 packed opening cells. Denote the remaining 56 products before unpacking by T₄, in order n=0,…,55. The first four T₅ rows are Y=U Z, meaning the 32 products of those four multipliers against the eight setup bands. All T₅ products use the same U.

In both versions use the following exterior T₄ comparison. Conditional on U,Z,O and the remaining 41 products of T₄, the three groups in this table are jointly independent uniform field products.

| Row of X₅ | Five T₄ product indices |
|---|---|
| 4 | 4,5,6,11,12 |
| 5 | 18,19,20,25,26 |
| 6 | 39,40,41,46,47 |

The n-th group starts at cell 560+6n. The indicated sets occupy 30 cells each in their own row. Since n mod 7 is at least 4, the setup addresses of these T₄ readings lie outside U. This disjointness does not prove their conditional law. One sufficient rank test is surjectivity of these fifteen readings on the original pre-T₄ directions holding U and all other T₄ readings. The test itself is known before T₄.

**Version with a partial correction.** Keep d₄=0 and require C_Z≤0, where C_Z is the correction of [images](../images.md) for Y alone, computed on the original leaf after T₄. Use these together with the preceding sufficient rank test on the original tree. At fixed earlier leaf the greedily omitted coordinates for Y are known before T₄, since the relevant direction space is the kernel of T₄ and Z is already known. Thus C_Z depends on the setup only through Y at that leaf. It stays fixed during the exterior comparison. After that comparison integrate Y with its correction at fixed T₄, then integrate T₄ on d₄=0. These ranks are not inferred from any marginal law.

**Version with no correction.** Use the exterior comparison and the following two further laws on the original retained submeasure.

1. At fixed Z,O,Y the 56 T₄ products are independent uniform field products.
2. On the four-row rank event choose the first four independent multiplier columns on each sign of Z. In each band take the same four pivot positions on that sign. Form the contribution to Y of the nonpivot terms, separately on each sign. Conditional on Z and these complementary contributions only, the joint law of the 64 selected sign elements (four per sign per band) is bounded by 1.01 times the uniform law on them.

Indeed [z4](z4.md) leaves full row ranks outside mass below 2⁻¹⁴³. Then the two four-by-four pivot matrices are invertible over their fields. Adding the fixed complementary terms shows that the marginal of Y given just Z is dominated by 1.01 times uniform. The pivot test does not condition on O,T₄, earlier matrices, or the full prefix. It remains an unproved setup comparison even if all exterior ranks pass. The first law will remove the need to retain O when this second test is used.

## The comparison at one row

Write s for one of the nine [terminal tilts](finish5.md#pointwise-terminal-price). Use the true L5 carry estimate of [terminal](terminal.md#the-response-weight-and-the-carry) before Hölder. With h=1/16, t=s(1+17/4096), S=1457283367, and a=s(1+h)/4096 it gives on passage

    exp(sR) ≤ exp(2aS) exp(tL−aA).

Here L is weighted low-residue energy, A is raw energy on the singleton sites. Use this positive majorant on all mask proposals. Each column contributes its own factor. Every L5 opening row has a factor exp(sP) depending only on that row, and each T₅ row has eight individual image factors.

Condition as in the exterior comparison. For one of rows 4,5,6 take its five fresh products D, freezing the other donors temporarily. The eight T₅ values in this row equal a translation plus W_U(D), the setup products on its 30 donor cells. Let χ be any fixed nontrivial character of the eight outputs, and f(D) a fixed phase of modulus one. For the original unconditioned U,

    E_U | E_D f(D) χ(W_U(D)) |² = p^(−640) < 2^(−20478).

In the square, distinct D,D′ differ in at least one unpacked cell. Packing is injective, and the resulting nonzero cell difference is a unit in both factors. Its coefficients have absolute value at most 126, so vanishing on a sign would force every pair of squared coefficients to sum to zero modulo p and hence as integers. Therefore W_U(D)−W_U(D′) is uniform on the eight bands when U has its original law. This proves the displayed identity. The inner D is an auxiliary uniform integral throughout this calculation.

For fixed mask, point and tilt expand the eight image exponentials in characters, along with the opening exponential for this row and all response factors on the touched columns. Remove any already omitted factors. The terms with trivial image character give the exact original integral on the donors with the T₅ row replaced by its independent uniform mean. In other terms the opening characters are linear phases in packed cells, up to constants from the translation. For the response use period-64 Fourier expansion of exp(tL) and the real Gaussian characteristic function for exp(−aA), with covariance 2a on the singleton sites. Thus the phases f on D depend only on the fixed frequencies, proposal mask and point. All dependence on shifts and on other donors is through constant phases of modulus one. Use the absolute coefficients as a normalized mixture. Over U the expected square of the mixture root mean square is bounded as above, including continuous Gaussian mixtures. Except on mass 2⁻²⁰⁰ the mixture root mean square is at most 2^(−10239+100).

Exclude bad prefixes using the *original* U, presampling all 4096 L5 proposals and the point, independently of it. The three rows, up to four subsets of earlier deletions per row, and nine tilts cost below 2⁻¹⁸⁰ in total. These tests can be kept during the exterior comparison since it explicitly holds U. No frequency bound on U conditional on the earlier readings is used.

## Absolute Fourier cost

Let B(t)=224t(342+2t·1024²/8). For one polynomial the absolute Fourier sum of its true digit-energy exponential is at most exp(J(s)), where

    J(s) = Σ_{j=0}⁴ log_pair(j,10⁶s)/10⁶ + 5B(s) + 224·600s.

Here log_pair is [the period conversion](../precursor/seedprices.py) of [seed](../precursor/seed.md#range). Its derivation works at every j=0,…,4 since 64^(j+1) divides 2³². The normalization removed in each plane costs at most exp(B(s)) by Hoeffding on [0,1024], with mean ≤342. The top digit has at most five consecutive constant intervals on centered representatives. Its quotient increments once per 64⁵, and its square is at most four. Each interval indicator has prime Fourier norm below 24 by the geometric sum, bounding the pair at ±j by 1/j and adding the constant term. Expand the exponential around one and use exp(4u)−1≤5u for u=s,2s. This gives the final top cost. Multiply norms by submultiplicativity.

Each touched low-residue column costs exp(224·1024t), by shifted nonnegativity as in [seed](../precursor/seed.md#transfer-of-an-exponential-test). The Gaussian has mass one. The log cost for one transfer is at most

    J* = 9J(s)+30·224·1024t.

Consequently its nonconstant error is bounded by δ=2^(−10239+100) exp(J*)<1, times the remaining untouched positive factors. In this error drop the eight T₅ exponentials, the affected opening row and the touched response factors. The main term keeps the latter two kinds of factors unchanged. The other rows' T₅ products do not use these donors. Apply the comparisons successively to rows 4,5,6, at each step integrating over the other groups with the original product law. A previously erased response factor stays erased even if a later donor also enters its column. After all three comparisons discard the prefix indicator from each positive bound.

## Paying for the errors

The principal integral now has exactly the old independent image price for the final 24 T₅ products. In the partial version integrate Y as specified above. In the other version first integrate T₄ given Z,O,Y. The response and remaining opening estimates of [pair](pair.md) and [finish5](finish5.md) are uniform in the translations from Z,O. After them only Z, the fresh point and the 32 Y image factors remain. Apply the second marginal comparison. Thus all the old terminal prices apply, with the single multiplier 1.01 in the latter version. The old cutoff and cap choices are made from Z and the fresh point. A cap of one can be used on a branch where it is cheaper without any exponential comparison there.

For each of at most seven errors charge δ only once. At least eight image factors have been removed. Dominate all remaining opening factors by exp(s·7·224·5124). Drop the negative A terms and restore any removed low factors, which are at least one. The ordinary T₄ comparison now bounds the raw exponential by

    η^(56·128) (1+1/(4·64³))^128 exp(128B(t)).

Indeed use the [ordinary donor order](terminal.md#low-digits-under-the-t4-projection) without opening reservations. Conditional on parity each digit is uniform on its parity class, with mean square at most 342. Hoeffding gives B(t) without any variation estimate on the parities. The remaining at most 48 image factors have uniform grid price ≤η^(48·128) exp(48(5B(s)+224·4s)). Use the same order of integration as on the principal branch for these two comparisons. The two density factors and the donor correction together cost less than two.

Including the threshold H=36624205, [tail.py](tail.py) verifies

    J* + s·7·224·5124 + 128B(t) + 48(5B(s)+224·4s) + 2aS − sH < 9900 log 2.

After all attempts, tilts and error terms this costs less than 2⁻²⁰⁰ apart from the possible 1.01 multiplier. No conditioning on the selected index is needed. Use a union bound on the prospective L5 draw indices for positive integrals, keeping the original pass implication before the majorization. The common endpoint exclusion is charged once as in the old proof. Combining all costs gives

    1.01 · 2.7 · 40.96 exp(−96) + 2⁻¹⁴² < 5 · 2⁻¹³⁴.

This argument does not supply the earlier marginal laws, prove the three new comparisons, or give an unrestricted terminal field.
