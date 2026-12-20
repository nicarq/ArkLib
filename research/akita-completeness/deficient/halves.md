# A separate forward test on each big sign

Fix z in the T1 window experiment of `reverse/README.md`. Let P be the combined span of z and all nine whole T1 products. Let $D_0=f+g+\max(u,v)$ with ranks before revealing the target. On either big sign s define
$$
 p_s=\dim(P_s\cap Z_K).
$$
A missed comparison requires $p_s\ge4D_0$ **on each sign separately**. More precisely take any set of retained halves whose words are jointly uniform conditional on z. The projection of $P_s\cap Z_K$ to their corresponding big target coordinates must be onto. Otherwise the sparse-character failure probability on this z fiber is below $2^{-3645}$.

There are at least $D_0$ such halves. Process interiors in index order. For a row gaining both signs take both halves. For a row gaining only one sign take one half, since one sign with the other fixed maps bijectively onto either half. Each selection is uniform conditional on all previous whole products. Finally take $\max(u,v)$ endpoint halves independent on the sign of larger remaining endpoint rank. Their joint retained values are uniform given the interiors by varying that sign alone. All choices depend on z and the linear maps.

## A projection of independent digits

Suppose a chosen set consists of m halves and put $k=4m$. The source occupies k big entries. Compare the $1024m$ uniform words with the full independent hexadecimal digit grid. Injectivity costs $(2^{32}/q)^{1024m}<2$. A projection of the allowed pullbacks of a fixed nonzero sparse functional must lie in a big-component subspace W of dimension at most $k-1$. Each big component has 1,024 scalar coordinates, paired across offsets 1,024 apart before the projection.

* When both small components of the functional are active, the pullback on a single small entry is invertible linear in the packed digits. Undo it and the packing after big projection. The same operations work on each of the two paired pieces, so they commute with forming the big projection over the scalar field. This produces $1024k$ independent pairs of the form $a+\eta b$, where $\eta^2=-1$. Each has maximum atom $16^{-2}$ by shortness. W leaves at least 1,024 scalar conditions. Pivot counting gives a hit probability at most $16^{-2048}$ on the independent grid.
* For one active small component, each projected small block lies in the paired subspace whose second 64 entries equal the first 64 scaled by a fixed square root of minus one. This applies to the eight remaining small blocks per big projection. As in `frequency/argument.md`, the shift by 64 sends the paired subspace to one disjoint from itself. On the projected big sign a chain has 16 chunks. The two pair requirements would make extension by 16 chunks multiply each entry by $\sigma^{16}=1$, whereas the big shift uses a scalar $\eta$ with $\eta^2=-1$. Hence every such entry vanishes. Since W is shift stable, the intersection has scalar dimension at most $512(k-1)$.

  Undo the small component multiplier and apply the invertible three-coordinate change from `frequency/argument.md`. The pairing of the small projection matches j with $j+64$ for $0\le j<64$ in the raw input to `pack`. The formula $p_j+\sigma p_{4-j}=2(a_j+\sigma b_{4-j})$ uses a second triple b already indexed in reverse, so the two reversals cancel. The singleton obeys the same pairing. `raw_mates.py` verifies both signs on every basis vector. The big projection combines two such pairs. For each scalar the result is
  $$
       a+\sigma b+\eta(c+\sigma d),
       \qquad \sigma^2=\eta^2=-1,
  $$
  on four disjoint digits. The $512k$ results are independent on the full grid. Fixing c and d leaves a pair with atom $16^{-2}$ by shortness. The intersection therefore costs at most $16^{-1024}$ by 512 missing pivots.

Sum over fewer than $2^{450}$ sparse characters and the digit comparison factor, giving the stated probability. A violating sign and set of halves are chosen by their directions. One can take the first by index, with no union over subsets. The same argument works conditional on any additional whole products. Pullbacks on those fixed products become constants, so use an affine translate of the space supported on the remaining coordinates. The bound on its direction is unchanged.

## Consequence for counting

When $P\subset L+Z_K$, the intersection on each sign has dimension $a_s+j_s$, where $a_s=\dim(L_s\cap Z_K)$ and $j_s$ is the sign increment. Hence the count can set $a_s=4D_0-j_s$ for each sign. These are lower bounds and decreasing the true ranks relaxes the code. In the endpoint comparison after all interiors are known, substitute $P_0$ for L and E for K, so that $A_s=4\max(u,v)-u_s$ is a lower bound on $\dim(P_{0,s}\cap Z_E)$. The separate-sign test does not require zero remaining rank. Only the substitutions in this paragraph use the zero-rank hypotheses.

Run `bash check.sh` to verify the projection and the raw positions against the actual packing and replay both endpoint and half tests.
