"""Toy-ring checks of the F' rows, extraction, shifted-limb norm check and attacks.

Ring R = Z_q[X]/(X^d + 1), q = 12289, d = 16. The fold response uses base b = 8 with
delta_f = 2 digits and common range base b_star = 8, so Delta_f = 7 * 9 = 63 (paper (78)).
Response offsets o are uniform on [-b/2, b/2) as in completeness.md Section 2.5.
Variant Q offsets u_t, u_e on the inner images and partials are included.
Each check prints PASS or raises. Run: python3 -I rows_check.py > rows_check.log
"""

import itertools
import random

Q = 12289
D = 16
B_OPEN, DEPTH_OPEN = 8, 5  # full-field digits, 8^5 >= Q
B, DELTA_F = 8, 2  # response base and depth
B_STAR = 8
RNG = random.Random(20261224)


def check(name, cond):
    if not cond:
        raise AssertionError(name)
    print("PASS", name)


def centered(x, q=Q):
    x %= q
    return x - q if x > q // 2 else x


def mul(a, b):
    out = [0] * D
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                k = i + j
                if k < D:
                    out[k] += x * y
                else:
                    out[k - D] -= x * y
    return out


def add(a, b):
    return [x + y for x, y in zip(a, b)]


def sub(a, b):
    return [x - y for x, y in zip(a, b)]


def modq(a):
    return [x % Q for x in a]


def matvec(mat, vec):
    rows = []
    for row in mat:
        acc = [0] * D
        for entry, x in zip(row, vec):
            acc = add(acc, mul(entry, x))
        rows.append(modq(acc))
    return rows


def evaluate(p, alpha):
    acc = 0
    for c in reversed(p):
        acc = (acc * alpha + c) % Q
    return acc


def kernel(c, alpha):
    """kappa_{c,alpha}(j) of (117) by the wraparound recurrence (residue.rs:91-121)."""
    ad1 = (pow(alpha, D, Q) + 1) % Q
    k = [evaluate(c, alpha)]
    for j in range(D - 1):
        k.append((alpha * k[-1] - c[D - 1 - j] * ad1) % Q)
    return k


def balanced(v, base, depth):
    digits = []
    for _ in range(depth):
        r = v % base
        if r >= base // 2:
            r -= base
        digits.append(r)
        v = (v - r) // base
    return digits, v  # v != 0 means the value is outside the depth-digit interval


def field_digits(x):
    ds, carry = balanced(centered(x), B_OPEN, DEPTH_OPEN)
    assert carry == 0
    return ds


def recompose(ds, base):
    return sum(dg * base**i for i, dg in enumerate(ds))


def sparse(weight):
    c = [0] * D
    for pos in RNG.sample(range(D), weight):
        c[pos] = RNG.choice([1, -1])
    return c


def invert(c):
    """Solve c * x = 1 in R by Gaussian elimination on the multiplication matrix."""
    cols = [modq(mul(c, [1 if i == j else 0 for i in range(D)])) for j in range(D)]
    aug = [[cols[j][i] for j in range(D)] + [1 if i == 0 else 0] for i in range(D)]
    for col in range(D):
        piv = next((r for r in range(col, D) if aug[r][col] % Q), None)
        if piv is None:
            return None
        aug[col], aug[piv] = aug[piv], aug[col]
        inv = pow(aug[col][col], Q - 2, Q)
        aug[col] = [(v * inv) % Q for v in aug[col]]
        for r in range(D):
            if r != col and aug[r][col]:
                f = aug[r][col]
                aug[r] = [(x - f * y) % Q for x, y in zip(aug[r], aug[col])]
    return [aug[i][D] for i in range(D)]


N_A_ROWS, M_A, BLOCKS = 2, 3, 4
A = [[[RNG.randrange(Q) for _ in range(D)] for _ in range(M_A)] for _ in range(N_A_ROWS)]
a_pub = [[RNG.randrange(Q) for _ in range(D)] for _ in range(M_A)]
src = [[[RNG.randrange(-1, 2) for _ in range(D)] for _ in range(M_A)] for _ in range(BLOCKS)]
t = [matvec(A, s) for s in src]
e = [matvec([a_pub], s)[0] for s in src]
u_t = [[[RNG.randrange(Q) for _ in range(D)] for _ in range(N_A_ROWS)] for _ in range(BLOCKS)]
u_e = [[RNG.randrange(Q) for _ in range(D)] for _ in range(BLOCKS)]
t_hat = [[[field_digits(x + y) for x, y in zip(t[i][r], u_t[i][r])] for r in range(N_A_ROWS)] for i in range(BLOCKS)]
e_hat = [[field_digits(x + y) for x, y in zip(e[i], u_e[i])] for i in range(BLOCKS)]
t_star = [[modq([recompose(ds, B_OPEN) - u for ds, u in zip(t_hat[i][r], u_t[i][r])]) for r in range(N_A_ROWS)] for i in range(BLOCKS)]
e_star = [modq([recompose(ds, B_OPEN) - u for ds, u in zip(e_hat[i], u_e[i])]) for i in range(BLOCKS)]


def response(ch):
    z = [[0] * D for _ in range(M_A)]
    for i in range(BLOCKS):
        z = [add(zj, mul(ch[i], sj)) for zj, sj in zip(z, src[i])]
    return z


def draw_offset():
    return [[RNG.randrange(-B // 2, B // 2) for _ in range(D)] for _ in range(M_A)]


def decompose_response(z, o):
    yhat = []
    for zj, oj in zip(z, o):
        row = []
        for zc, oc in zip(zj, oj):
            ds, carry = balanced(zc + oc, B, DELTA_F)
            assert carry == 0, "honest y outside the canonical interval"
            row.append(ds)
        yhat.append(row)
    return yhat


def z_from(yhat, o):
    """z := G yhat - o, the response every F' row and the norm check read."""
    return [[recompose(ds, B) - oc for ds, oc in zip(row, orow)] for row, orow in zip(yhat, o)]


def a_row(ch, yhat, o):
    lhs = [[0] * D for _ in range(N_A_ROWS)]
    for i in range(BLOCKS):
        lhs = [add(lhs[r], mul(ch[i], t_star[i][r])) for r in range(N_A_ROWS)]
    return [modq(x) for x in lhs] == matvec(A, z_from(yhat, o))


def fold_row(ch, yhat, o):
    lhs = [0] * D
    for i in range(BLOCKS):
        lhs = add(lhs, mul(ch[i], e_star[i]))
    return modq(lhs) == matvec([a_pub], z_from(yhat, o))[0]


# 1. Honest rows (104^F') and (103^F').
target = 2
while True:
    c0, c1 = sparse(3), sparse(3)
    cbar = sub(c1, c0)
    cbar_inv = invert(modq(cbar))
    if cbar_inv is not None:
        break
base = [sparse(3) for _ in range(BLOCKS)]
children = []
for cq in (c0, c1):
    ch = base[:]
    ch[target] = cq
    children.append(ch)
o_shared = draw_offset()  # keyed at the fold-challenge key, so both siblings read it
zs = [response(ch) for ch in children]
yhats = [decompose_response(z, o_shared) for z in zs]
check("honest A row (104^F'): sum c_i t*_i = A (G yhat - o)", all(a_row(ch, yh, o_shared) for ch, yh in zip(children, yhats)))
check("honest fold row (103^F'): sum c_i e*_i = a^T (G yhat - o)", all(fold_row(ch, yh, o_shared) for ch, yh in zip(children, yhats)))
check("every committed response digit lies in A_{b_star}", all(-B_STAR // 2 <= dg < B_STAR // 2 for yh in yhats for row in yh for ds in row for dg in ds))

# 2. Sibling extraction (Theorem 10.31 with z := G yhat - o).
z0, z1 = (z_from(yh, o_shared) for yh in yhats)
diff = [sub(x, y) for x, y in zip(z1, z0)]
check("siblings: z1 - z0 = G(yhat1 - yhat0), the offset cancels", diff == [[recompose(d1, B) - recompose(d0, B) for d1, d0 in zip(r1, r0)] for r1, r0 in zip(yhats[1], yhats[0])])
delta_f = (B_STAR - 1) * (B**DELTA_F - 1) // (B - 1)
check("siblings: ||z1 - z0||_inf <= Delta_f (78)", max(abs(x) for row in diff for x in row) <= delta_f)
s_star = [modq(mul(cbar_inv, modq(dj))) for dj in diff]
check("extraction recovers the honest block", s_star == [modq(sj) for sj in src[target]])
check("extraction: A s* = G t_hat - u_t", matvec(A, s_star) == t_star[target])
check("extraction: a^T s* = G e_hat - u_e", matvec([a_pub], s_star)[0] == e_star[target])

# 3. Certified difference envelopes, exhaustive over one coordinate.
alphabet = range(-B_STAR // 2, B_STAR // 2)
window = range(-B // 2, B // 2)
vals = [recompose(ds, B) for ds in itertools.product(alphabet, repeat=DELTA_F)]
shared = max(abs(v - w) for v in vals for w in vals)
mismatched = max(abs((v - o1) - (w - o2)) for v in vals for w in vals for o1 in window for o2 in window)
single = max(abs(v - o1) for v in vals for o1 in window)
check(f"shared offsets: certified difference envelope = Delta_f = {delta_f}", shared == delta_f)
check(f"mismatched offsets: envelope = Delta_f + (b - 1) = {delta_f + B - 1}", mismatched == delta_f + B - 1)
beta = (B_STAR // 2) * (B**DELTA_F - 1) // (B - 1)
check(f"single response: envelope {single} = beta_fold + b/2 - 1 (77 plus offset), used by no instance", single == beta + B // 2 - 1)

# 4. Shifted-limb integer norm (86'), (87'), (88') against the exact sum of squares.
N_A = M_A * D
BLOCK = 16


def gram_claims(yhat, o, q):
    """Field claims p'_{t,a,a'} with limb 0 shifted by -o, reduced mod q."""
    flat0 = [ds[0] - oc for row, orow in zip(yhat, o) for ds, oc in zip(row, orow)]
    flat1 = [ds[1] for row in yhat for ds in row]
    limbs = (flat0, flat1)
    claims = {}
    for t0 in range(0, N_A, BLOCK):
        for a, a2 in ((0, 0), (0, 1), (1, 1)):
            claims[(t0, a, a2)] = sum(limbs[a][u] * limbs[a2][u] for u in range(t0, min(t0 + BLOCK, N_A))) % q
    return claims


def reconstruct(claims, q):
    total = 0
    for (t0, a, a2), p in claims.items():
        lift = centered(p, q)
        total += (B ** (a + a2)) * lift * (1 if a == a2 else 2)
    return total


def true_norm(yhat, o):
    return sum(x * x for row in z_from(yhat, o) for x in row)


bound_shift = BLOCK * (B_STAR // 2 + B // 2 - 1) ** 2
check(f"(87') holds in the toy: |I_t| * 7 * 7 = {bound_shift} < q/2", bound_shift < Q // 2)
ok = True
for _ in range(2000):
    yh = [[[RNG.choice(alphabet) for _ in range(DELTA_F)] for _ in range(D)] for _ in range(M_A)]
    o = draw_offset()
    ok &= reconstruct(gram_claims(yh, o, Q), Q) == true_norm(yh, o)
extreme = [[[-B_STAR // 2, -B_STAR // 2] for _ in range(D)] for _ in range(M_A)]
o_ext = [[B // 2 - 1] * D for _ in range(M_A)]
ok &= reconstruct(gram_claims(extreme, o_ext, Q), Q) == true_norm(extreme, o_ext)
check("Prop 6.5': reconstruction from shifted limbs = sum (G yhat - o)^2 for adversarial digits", ok)

# 5. Hazard H1: the code's claim bound |p| <= block * (b/2)^2 rejects honest shifted claims.
code_bound = BLOCK * (B_STAR // 2) ** 2
def rejections(make_z, runs=400):
    count = 0
    for _ in range(runs):
        z = make_z()
        o = draw_offset()
        claims = gram_claims(decompose_response(z, o), o, Q)
        count += any(abs(centered(p)) > code_bound for p in claims.values())
    return count


worst_case = rejections(lambda: [[3 + B * RNG.randrange(-2, 2) for _ in range(D)] for _ in range(M_A)])  # z = 3 mod b
typical = rejections(lambda: [[RNG.randrange(-20, 20) for _ in range(D)] for _ in range(M_A)])
print(f"INFO H1 rejection counts out of 400: z = 3 mod b -> {worst_case}, uniform z -> {typical}")
check("H1: the unshifted claim bound block*(b/2)^2 rejects some honest F' proofs", worst_case > 0)

# 6. Attack: lift overflow when (87') fails (toy modulus 1031 for the norm statement only).
QN = 1031
bad = [[[3, 1] for _ in range(D)] for _ in range(M_A)]  # yhat_0 = 3, yhat_1 = 1
o_bad = [[-4] * D for _ in range(M_A)]  # limb 0 = 3 - (-4) = 7
claims = gram_claims(bad, o_bad, QN)
e_true, e_rec = true_norm(bad, o_bad), reconstruct(claims, QN)
s_max = e_rec
check(f"overflow: |I_t| * 49 = {BLOCK * 49} vs q'/2 = {QN // 2} violates (87')", BLOCK * 49 >= QN // 2)
check(f"overflow: true F_q claims lift to E_rec = {e_rec} = E_true - 3q' with E_true = {e_true}, so a cap S_max = E_rec passes", e_true - e_rec == 3 * QN and e_rec <= s_max < e_true)
check("overflow: the claims also pass the code's magnitude check block*(b/2)^2", all(abs(centered(p, QN)) <= code_bound for p in claims.values()))

# 7. Quotient-free target: -A o enters reduced; realization (b) via plane-0 weights.
alpha = RNG.randrange(1, Q)
tau = [RNG.randrange(Q) for _ in range(N_A_ROWS)]
o = draw_offset()
yh = yhats[0]
target_reduced = sum(tau[r] * evaluate(matvec(A, o)[r], alpha) for r in range(N_A_ROWS)) % Q
via_kernels = sum(tau[r] * sum(o[j][k] * kernel(A[r][j], alpha)[k] for j in range(M_A) for k in range(D)) for r in range(N_A_ROWS)) % Q
check("(120^F'): tau-batched (A o mod X^d+1)(alpha) = sum_j,k o_jk kappa_{A_rj,alpha}(k)", target_reduced == via_kernels)
weight = {(j, a, k): sum(tau[r] * (B**a) * kernel(A[r][j], alpha)[k] for r in range(N_A_ROWS)) % Q for j in range(M_A) for a in range(DELTA_F) for k in range(D)}
lhs_shifted = sum(weight[(j, a, k)] * yh[j][k][a] for j in range(M_A) for a in range(DELTA_F) for k in range(D)) - sum(weight[(j, 0, k)] * o[j][k] for j in range(M_A) for k in range(D))
rhs = sum(tau[r] * evaluate(matvec(A, z_from(yh, o))[r], alpha) for r in range(N_A_ROWS)) % Q
check("realization (b): sum_x m(x)(w(x) - u_bar(x)) = tau-batched (A(G yhat - o))(alpha)", lhs_shifted % Q == rhs)
unreduced = sum(tau[r] * sum(evaluate(A[r][j], alpha) * evaluate(o[j], alpha) for j in range(M_A)) for r in range(N_A_ROWS)) % Q
check("A8-type hazard: the unreduced A(alpha) o(alpha) differs from the reduced target", unreduced != target_reduced)

# 8. Attack: a response offset fixed after alpha passes the evaluated row with a false ring row.
forged = [[[RNG.choice(alphabet) for _ in range(DELTA_F)] for _ in range(D)] for _ in range(M_A)]
ch = children[0]
lhs_ring = [[0] * D for _ in range(N_A_ROWS)]
for i in range(BLOCKS):
    lhs_ring = [add(lhs_ring[r], mul(ch[i], t_star[i][r])) for r in range(N_A_ROWS)]
r0 = 0
o_late = draw_offset()
gap = (evaluate(modq(lhs_ring[r0]), alpha) - evaluate(matvec(A, z_from(forged, o_late))[r0], alpha)) % Q
k0 = kernel(A[r0][0], alpha)[0]
o_late[0][0] = (o_late[0][0] - gap * pow(k0, Q - 2, Q)) % Q  # solve the evaluated row for one offset entry
ev = (evaluate(modq(lhs_ring[r0]), alpha) - evaluate(matvec(A, z_from(forged, o_late))[r0], alpha)) % Q
check("late offset: the evaluated A row at alpha holds", ev == 0)
check("late offset: while the ring A row is false", modq(lhs_ring[r0]) != matvec(A, z_from(forged, o_late))[r0])

# 9. Hazard H2: decomposing y with the admission test left on z truncates the carry.
z_edge = [[26] + [0] * (D - 1)] + [[0] * D for _ in range(M_A - 1)]
o_edge = [[3] + [0] * (D - 1)] + [[0] * D for _ in range(M_A - 1)]
lo = -(B // 2) * (B**DELTA_F - 1) // (B - 1)
hi = (B // 2 - 1) * (B**DELTA_F - 1) // (B - 1)
y_edge = z_edge[0][0] + o_edge[0][0]
ds, carry = balanced(y_edge, B, DELTA_F)
check(f"H2: z = 26 is admitted on [{lo},{hi}] but y = {y_edge} is not, and dropping the carry recomposes {recompose(ds, B)}", lo <= 26 <= hi and not lo <= y_edge <= hi and carry != 0 and recompose(ds, B) != y_edge)

print("all checks passed")
