# Fixed-X₂ diagnostics for the L4 prices

Run `python3 -B cashreplay.py` and `python3 -B rayreplay.py` beside the included text files. These are two floating point diagnostics for [the clipped score](cash4.md) and [the full first-frequency comparison](fullray.md). Neither is used by a mathematical price certificate. To regenerate the samples use the [paired archives](../paired/README.md) from the seed-991 study with their runs directory as RUNS. The archive generator must have finished first. The random setups belong to a separate simulation. Example commands on macOS, using zsh from the terminal directory, with a new scratch directory as OUT,

    for f in cashreplay rayreplay
    do
      clang++ -std=c++20 -O3 -Wall -Wextra -Werror -DACCELERATE_NEW_LAPACK \
        -framework Accelerate "$f.cpp" -o "$OUT/$f"
      VECLIB_MAXIMUM_THREADS=1 "$OUT/$f" 80 991 \
        "$RUNS"/iid*-{1,fresh} "$RUNS"/dig64-{1,native} "$RUNS"/random-{1,native} >"$OUT/$f.txt"
      diff -u "$f.txt" "$OUT/$f.txt"
    done

In each of 28 archived X₂ states the L2 input is padded to 30·1024·128 bytes. The control replays the recorded first L2 mask and asserts byte identity of the 3072 packed Z₂ cells against the recorded X₃. The following 80 trials are illustrative fresh prospective masks from the first 2⁹⁸ support ranks and independent sign bits. The code checks the L2 range and would print fail for a nonpassing proposal. All 2240 passed. It holds the L2 opening fixed, substitutes packed means on all T₂ cells, and uses newly generated independent comparison bits for the final 192 cells. These are evaluations of the majorant, not new proofs, setups or estimates conditional on a rank test. Each program uses the same mt19937_64 stream with seed 991. The first program additionally verifies ℓ by an independent direct evaluation on the pre-digit raw response. Its matrix calculation uses a four-residue Fourier basis, diagonalizing sixteen 48-dimensional complex blocks after the subtraction. Group one has the largest eigenvalue on all these records. The remaining frequencies enter both the trace and squared norm after taking positive parts.

On these draws the 5,070,000 middle-plus-high test, 712 centered profile, 5 compression and 23.55 earlier Rayleigh test of perturb4.md fail respectively 205, 71, 7 and 273 times. The a=5 clipped cost in cash4.md averages 2.338, with maximum single value 161.164 rounded up and largest 80-draw mean below 7.848. The sample correlation between μ and ℓ is .903 to three decimals. No implication on a fixed arbitrary input follows from this pool of repeated draws or the small per-archive means.

For the second statistic the direct frequency-domain calculation and the scalar column calculation agree on Q within .000003 after restoring the known diagonal shift. This is checked on all 2,268 lines, including the 28 controls. On the fresh draws the maximum observed value of the sufficient test in fullray.md was 6.482718. At u=6 there were 22 positive excesses, including one of 755.05. At u=6.5 there were none. Even a single unobserved tail could dominate an exponential expectation. These samples cannot certify that expectation for any input class.

## Center and Gram checks

The last nine columns of cashreplay.txt are the squared compression residual r, the three trace contributions (first six, seventh, remaining rows), and five Frobenius contributions (first six internally, first six with seventh, first seven with the rest, seventh internally, rest internally). Cross terms include both orientations. The last seven columns of rayreplay.txt give H and three pairs of signed linear term and energy difference for the 26 opening rows, four other rows and binary cells. The split keeps all four other rows. The diagnostic checks distinct nonconstant affine representatives there over the archived integer vectors.

On all 2268 records [rayreplay.py](rayreplay.py) checks the decomposition of [principal.md](principal.md) to within 6·10⁻⁸ in the printed Rayleigh score. It verifies the energy reconstruction from the trace and all three inequalities of [gramprice.md](gramprice.md). On fresh draws the means of H and 3g are 3.58838 and .29549, with maxima below 4.20681 and 1.26281. The largest log sample mean of the sixteen exponential scores at j₀=192 is 2.640 rounded up on the pool and below 4.480 on any one archive. The target 6.60 concerns a true expectation at every input and query. The input archives, fixed opening and hypothetical grids here do not sample that law.
