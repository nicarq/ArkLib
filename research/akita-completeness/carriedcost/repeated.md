# Using the same earlier-energy estimates when every root row is equal

Fix the same admissible nonzero root row $V$ at all 1,024 row indices and take any ordinary query fixed in advance. Use the honest shared ideal setup and independent coins. This note supplies the earlier cell estimates and one opening witness. The new T1 projections, repair or its equivalent, first two opening witnesses and image group estimates must be verified separately. In particular the full table of [price bounds](README.md) is conditional on those comparisons. The argument does not transfer a rank-44 condition to a rank-one matrix.

## The earlier L1 low and middle cells

Use **one** common uniform image $X$. The short unit of a nonzero row makes $X$ uniform before any stops. The mapping in [moving/history.hpp](../moving/history.hpp) places root row $i$ at the eleven slots starting at $16768+11i$. In a fixed S1 column the 44 T0 slots have each of the eleven slot numbers four times. This is also checked by [verify.py](verify.py). These 44 uses have independent signs and supports from their different S1 rows. The logical digit strings behind the four copies of a given slot are identical.

Follow [earlierenergy/earlier.md](../earlierenergy/earlier.md), sections “The repeated T0 image” through “The eight low L1 cells”. First remove irrelevant nonnegative restrictions, then average over the L1 proposal with $X$ fixed. The common 2,048-word grid for $X$ costs at most $(251/250)(2^{32}/q)^{2048}<201/200$ including selection, where $q=2^{32}-99$.

For the carried middle, delete the shifts meeting a top digit as in that proof. The other digits of $X$ are independent on the enlarged grid. Combine the four copies at one slot before integrating its remaining digits. With $r_*$ the maximum number of nonconstant locations in a lane, the independent-coordinate Hölder cost is now $r_*$. The resulting single-site kernel exponent is
$$
 -(.245/4)(4r_*)(1-\cos(2\pi v/128)).
$$
This is exactly the earlier $F_2$ exponent when its outer Cauchy step gives $2r_*$ and the multiplicity is two. In the notation of that proof, for $m$ nonconstant sites, each frequency $k$ pays at most
$$
 F_2(k)^{1180/(r_*m)}=(F_2(k)^2)^{1180/(2r_*m)}.
$$
The earlier $C(k)$ and $J(k)$ both dominate $F_2(k)^2$. Thus the existing exponential and spectral bounds for eight earlier middle cells apply. No independent repetition of the common image has been used.

For a nonparity low character the same triangular minor retains at least 98 independent forms per slot. At multiplicity four Jensen bounds the expectation of $\exp[-.98(1-|\cos|)]$ by the square root of its doubled-exponent expectation, at most $(3/5)^{1/2}$. Across the eleven slots the charge is at most $(3/5)^{98\cdot11/2}<2^{-390}$. For parity the 11 distinct slots are independent on the enlarged parity grid, including the top digit. Each support character has second moment at most $2^{-91}$ there. A fourth power costs at most its second moment since the modulus is at most one. This is stronger than the required $(2^{-91})^{11/2}$. These are the same low moment inputs.

The eight L1 high cells use the original 110-slot upper estimate. Each dense E1 marginal needs just one whole uniform label in its own row as in [fullcost/estimates.md](../fullcost/estimates.md). The selected Boolean evaluations in that proof discard other positions and the remaining E1 data are fixed before varying the point. If all root rows agree, every full label is a copy of $X$. Use a single such label for each marginal. The remaining old T1 cells use the single-cell comparison wherever the required conditional uniformity or zero condition has been established.

## An opening witness for block 14

Use the common-position and common-lane Boolean evaluations of the raw E1 polynomial differences from [fullcost/inputs.md](../fullcost/inputs.md). Block 14 contains S1 rows 64 through 95. Row 64 is entirely in the E0 range $15360,\ldots,16767$, determined by the input and setup-independent early coins. At common position zero the eleven rows 66 through 76 read **all eleven** slot types of $X$ exactly once, because $256$ is invertible modulo eleven. For each of these rows subtract the corresponding evaluation of row 64. Each lane of a slot then has just a fixed offset. The raw differences are available before digit extraction of the E1 point. No difference between two identical images is needed.

The resulting $176\times128$ matrix has entries, up to those fixed offsets, at digit addresses $2048u+16j+\ell$ for slot $u$, lane $\ell$ and coordinate $j$. For fixed $j$ the 176 distinct digits use 128 underlying words, with no digit address reused in another column. This is checked exhaustively in [verify.py](verify.py). Enlarge just the 128 words of one target column to the independent grid of ten lower digits and one five-valued top digit, then fix all other digits. This includes digits of these words used by other columns. The target column has independent entries, each atom at most $1/5$, even after the fixed offsets. The span of the other 127 columns has codimension at least 49. Pivoting on those 49 coordinates and summing over target columns gives raw failure at most
$$
 128(5\cdot8^{10}/q)^{128}5^{-49}.
$$
On full rank, the same integer-normal and degree-twelve point estimate of [fullcost/inputs.md](../fullcost/inputs.md) applies with its block-14 cost. This replacement does not require a new exceptional allowance.
