"""Toy-ring checks of the identities that soundness.md uses for variant Q.

Ring R = Z_q[X]/(X^d + 1) with small q and d. Each check prints PASS or raises.
The checks are mechanical evidence for the algebra, not proofs.
"""

import random

Q = 12289
D = 16
BASE = 8
DEPTH = 5  # 8^5 = 32768 >= Q
RNG = random.Random(20261223)


def rand_poly():
    return [RNG.randrange(Q) for _ in range(D)]


def small_poly(bound):
    return [RNG.randrange(-bound, bound + 1) % Q for _ in range(D)]


def add(a, b):
    return [(x + y) % Q for x, y in zip(a, b)]


def sub(a, b):
    return [(x - y) % Q for x, y in zip(a, b)]


def mul(a, b):
    out = [0] * D
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            k = i + j
            if k < D:
                out[k] = (out[k] + x * y) % Q
            else:
                out[k - D] = (out[k - D] - x * y) % Q
    return out


def mul_unreduced(a, b):
    out = [0] * (2 * D - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] = (out[i + j] + x * y) % Q
    return out


def evaluate(p, alpha):
    acc = 0
    for c in reversed(p):
        acc = (acc * alpha + c) % Q
    return acc


def matvec(mat, vec):
    rows = []
    for row in mat:
        acc = [0] * D
        for entry, x in zip(row, vec):
            acc = add(acc, mul(entry, x))
        rows.append(acc)
    return rows


def centered(x):
    x %= Q
    return x - Q if x > Q // 2 else x


def balanced_digits(x):
    """Balanced base-BASE digits in [-BASE/2, BASE/2 - 1] of the centered lift of x."""
    v = centered(x)
    digits = []
    for _ in range(DEPTH):
        r = v % BASE
        if r >= BASE // 2:
            r -= BASE
        digits.append(r)
        v = (v - r) // BASE
    if v != 0:
        raise ValueError("value not representable")
    return digits


def recompose(digits):
    return sum(dg * BASE**i for i, dg in enumerate(digits)) % Q


def decompose_poly(p):
    return [balanced_digits(c) for c in p]


def recompose_poly(dp):
    return [recompose(ds) for ds in dp]


def negative_binary(x, width):
    """Digits in {-1, 0} with x = sum 2^i xi_i mod Q (paper Section 4.5)."""
    y = (-x) % Q
    return [-((y >> i) & 1) for i in range(width)]


def mult_matrix(c):
    cols = []
    for j in range(D):
        e = [0] * D
        e[j] = 1
        cols.append(mul(c, e))
    return [[cols[j][i] for j in range(D)] for i in range(D)]


def solve_mod(mat, rhs):
    n = len(mat)
    aug = [row[:] + [rhs[i]] for i, row in enumerate(mat)]
    for col in range(n):
        piv = next((r for r in range(col, n) if aug[r][col] % Q), None)
        if piv is None:
            return None
        aug[col], aug[piv] = aug[piv], aug[col]
        inv = pow(aug[col][col], Q - 2, Q)
        aug[col] = [(v * inv) % Q for v in aug[col]]
        for r in range(n):
            if r != col and aug[r][col]:
                f = aug[r][col]
                aug[r] = [(a - f * b) % Q for a, b in zip(aug[r], aug[col])]
    return [aug[i][n] for i in range(n)]


def divide_by_unit(c, y):
    return solve_mod(mult_matrix(c), y)


def sparse_challenge(weight):
    c = [0] * D
    for pos in RNG.sample(range(D), weight):
        c[pos] = RNG.choice([1, Q - 1])
    return c


def unit_difference_pair(weight):
    while True:
        a, b = sparse_challenge(weight), sparse_challenge(weight)
        if divide_by_unit(sub(a, b), [1] + [0] * (D - 1)) is not None:
            return a, b


def kernel(c, alpha):
    """kappa_{c,alpha}(j) of (117) by the wraparound recurrence."""
    alpha_d_plus_one = (pow(alpha, D, Q) + 1) % Q
    k = [evaluate(c, alpha)]
    for j in range(D - 1):
        top = c[D - 1 - j]
        k.append((alpha * k[-1] - top * alpha_d_plus_one) % Q)
    return k


def check(name, cond):
    if not cond:
        raise AssertionError(name)
    print("PASS", name)


N_ROWS, WIDTH, BLOCKS, OMEGA = 2, 3, 4, 3
A = [[rand_poly() for _ in range(WIDTH)] for _ in range(N_ROWS)]
a_pub = [rand_poly() for _ in range(WIDTH)]
sources = [[small_poly(3) for _ in range(WIDTH)] for _ in range(BLOCKS)]
images = [matvec(A, s) for s in sources]
partials = [matvec([a_pub], s)[0] for s in sources]
u_t = [[rand_poly() for _ in range(N_ROWS)] for _ in range(BLOCKS)]
u_e = [rand_poly() for _ in range(BLOCKS)]
t_hat = [[decompose_poly(add(t, u)) for t, u in zip(images[i], u_t[i])] for i in range(BLOCKS)]
e_hat = [decompose_poly(add(partials[i], u_e[i])) for i in range(BLOCKS)]

check(
    "range: every offset digit lies in the balanced alphabet",
    all(-BASE // 2 <= dg < BASE // 2 for blk in t_hat for row in blk for coef in row for dg in coef),
)

target = 1
c0, c1 = unit_difference_pair(OMEGA)
base = [sparse_challenge(OMEGA) for _ in range(BLOCKS)]
children = []
for c_q in (c0, c1):
    ch = base[:]
    ch[target] = c_q
    children.append(ch)


def response(ch):
    z = [[0] * D for _ in range(WIDTH)]
    for i in range(BLOCKS):
        z = [add(zj, mul(ch[i], sj)) for zj, sj in zip(z, sources[i])]
    return z


def a_row_holds(ch, z, offsets):
    lhs = [[0] * D for _ in range(N_ROWS)]
    for i in range(BLOCKS):
        t_star = [sub(recompose_poly(t_hat[i][r]), offsets[i][r]) for r in range(N_ROWS)]
        lhs = [add(lhs[r], mul(ch[i], t_star[r])) for r in range(N_ROWS)]
    return lhs == matvec(A, z)


def e_row_holds(ch, z):
    lhs = [0] * D
    for i in range(BLOCKS):
        lhs = add(lhs, mul(ch[i], sub(recompose_poly(e_hat[i]), u_e[i])))
    return lhs == matvec([a_pub], z)[0]


zs = [response(ch) for ch in children]
check("honest A row (104') holds with offsets", all(a_row_holds(ch, z, u_t) for ch, z in zip(children, zs)))
check("honest fold-evaluation row (103') holds with offsets", all(e_row_holds(ch, z) for ch, z in zip(children, zs)))

c_bar = sub(c1, c0)
s_star = [divide_by_unit(c_bar, sub(z1, z0)) for z1, z0 in zip(zs[1], zs[0])]
t_star_q = [sub(recompose_poly(t_hat[target][r]), u_t[target][r]) for r in range(N_ROWS)]
check("sibling extraction: A s* = G t_hat - u_t (Theorem 10.31')", matvec(A, s_star) == t_star_q)
check(
    "sibling extraction: G e_hat - u_e = a^T s* (Theorem 10.31')",
    matvec([a_pub], s_star)[0] == sub(recompose_poly(e_hat[target]), u_e[target]),
)
check("sibling extraction recovers the honest block", s_star == sources[target])

alpha = RNG.randrange(Q)
ch, z = children[0], zs[0]
for r in range(N_ROWS):
    lhs_poly = [0] * (2 * D - 1)
    for j in range(WIDTH):
        lhs_poly = [(x + y) % Q for x, y in zip(lhs_poly, mul_unreduced(A[r][j], z[j]))]
    for i in range(BLOCKS):
        lhs_poly = [(x - y) % Q for x, y in zip(lhs_poly, mul_unreduced(ch[i], images[i][r]))]
    quotient = [0] * D
    rem = lhs_poly[:]
    for k in range(2 * D - 2, D - 1, -1):
        coef = rem[k]
        if coef:
            quotient[k - D] = coef
            rem[k] = 0
            rem[k - D] = (rem[k - D] - coef) % Q
    check("lift premise: unmodified residual divisible by X^d + 1", all(v == 0 for v in rem))
    eval_az = sum(evaluate(A[r][j], alpha) * evaluate(z[j], alpha) for j in range(WIDTH)) % Q
    eval_ct = sum(
        evaluate(ch[i], alpha) * (evaluate(recompose_poly(t_hat[i][r]), alpha) - evaluate(u_t[i][r], alpha))
        for i in range(BLOCKS)
    ) % Q
    residual = (eval_az - eval_ct - (pow(alpha, D, Q) + 1) * evaluate(quotient, alpha)) % Q
    check("lift route (114'): unchanged honest quotient satisfies the offset row", residual == 0)

for _ in range(20):
    c, u = sparse_challenge(OMEGA), rand_poly()
    al = RNG.randrange(Q)
    kap = kernel(c, al)
    if evaluate(mul(c, u), al) != sum(uj * kj for uj, kj in zip(u, kap)) % Q:
        raise AssertionError("kernel identity")
print("PASS quotient-free route: (c*u mod X^d+1)(alpha) = sum_j u_j kappa_{c,alpha}(j) (Lemma 7.3)")

WIDTH_BITS = Q.bit_length()
x_img = rand_poly()
u1 = rand_poly()
xi1 = [negative_binary((xv + uv) % Q, WIDTH_BITS) for xv, uv in zip(x_img, u1)]
check("compression digits of x + u lie in {-1, 0}", all(b in (-1, 0) for col in xi1 for b in col))
check(
    "compression recomposition (47'): G xi1 - u1 = x",
    [(sum(b * 2**i for i, b in enumerate(col)) - uv) % Q for col, uv in zip(xi1, u1)] == x_img,
)

u_other = [[rand_poly() for _ in range(N_ROWS)] for _ in range(BLOCKS)]
check("attack A3: same digits under a second offset fail the A row", not a_row_holds(ch, z, u_other))
diff = [sub(matvec(A, sources[0])[r], sub(recompose_poly(t_hat[0][r]), u_other[0][r])) for r in range(N_ROWS)]
check(
    "attack A3: the residual is the offset difference, not a kernel vector",
    diff == [sub(u_other[0][r], u_t[0][r]) for r in range(N_ROWS)],
)

forged = [[decompose_poly(rand_poly()) for _ in range(N_ROWS)] for _ in range(BLOCKS)]
late_alpha = RNG.randrange(1, Q)
while evaluate(ch[0], late_alpha) == 0:
    late_alpha = RNG.randrange(1, Q)
late_u = [[rand_poly() for _ in range(N_ROWS)] for _ in range(BLOCKS)]
r = 0
eval_az = sum(evaluate(A[r][j], late_alpha) * evaluate(z[j], late_alpha) for j in range(WIDTH)) % Q


def eval_ct_with(offsets):
    return sum(
        evaluate(ch[i], late_alpha)
        * (evaluate(recompose_poly(forged[i][r]), late_alpha) - evaluate(offsets[i][r], late_alpha))
        for i in range(BLOCKS)
    ) % Q


gap = (eval_az - eval_ct_with(late_u)) % Q
late_u[0][r][0] = (late_u[0][r][0] - gap * pow(evaluate(ch[0], late_alpha), Q - 2, Q)) % Q
check("attack A2': an offset chosen after alpha satisfies the evaluated row", (eval_az - eval_ct_with(late_u)) % Q == 0)
ring_lhs = [0] * D
for i in range(BLOCKS):
    ring_lhs = add(ring_lhs, mul(ch[i], sub(recompose_poly(forged[i][r]), late_u[i][r])))
check("attack A2': while the ring row it certifies is false", ring_lhs != matvec(A, z)[r])

print("all checks passed")
