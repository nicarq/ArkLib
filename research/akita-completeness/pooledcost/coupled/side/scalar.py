def simplex(A, b):
    n = len(A)
    m = len(A[0])
    M = [
        list(row) + [float(j == i) for j in range(n)] + [v]
        for i, (row, v) in enumerate(zip(A, b))
    ]
    M.append([-1.0] + [0.0] * (m + n))
    basis = list(range(m, m + n))
    for a in range(1000):
        p = min(range(m + n), key=lambda j: M[-1][j])
        if M[-1][p] >= -1e-10:
            x = [0.0] * (m + n)
            for i, j in enumerate(basis):
                x[j] = M[i][-1]
            return x[:m]
        opts = [i for i in range(n) if M[i][p] > 1e-9]
        assert opts
        i = min(opts, key=lambda k: M[k][-1] / M[k][p])
        basis[i] = p
        M[i] = [x / M[i][p] for x in M[i]]
        for k in range(n + 1):
            if i != k:
                s = M[k][p]
                M[k] = [x - s * y for x, y in zip(M[k], M[i])]
    raise AssertionError
