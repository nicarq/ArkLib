import sys
from pathlib import Path

import numpy as np
from shapeinputs import inputs

stats = [[], []]
for folder in sorted(Path(sys.argv[1]).iterdir()):
    if not (folder / "L3_n0_input.i8").is_file() or folder.name.startswith("zero-"):
        continue
    for j, C in enumerate(inputs(folder, True)):
        w, X = np.linalg.eigh(C)
        i = np.argmax(w[:, -1])
        u = X[i, :, -1]
        a = w[i, -1]
        R = C.copy()
        R[i] -= a * np.outer(u, u.conj())
        H = R.reshape(16, 12, 4, 12, 4)
        D = H[:, np.arange(12), :, np.arange(12), :].transpose(1, 0, 2, 3)
        diag = (
            np.fft.fft(np.fft.ifft(D, axis=-1), axis=-2)
            .diagonal(axis1=-1, axis2=-2)
            .real.mean(0)
        )
        assert abs(diag.sum() * 32 + 2 * a) < 1e-6
        stats[j].append(
            [
                31 * diag.max(1).sum(),
                abs(diag - diag.max(1)[:, None]).max(),
                a,
                abs(np.linalg.eigvalsh(R)).max(),
                (-np.linalg.eigvalsh(D).min((0, 2)) + diag.max(1)).max(),
                diag.min(),
                diag.max(),
                32 * (diag**2).sum(),
                2 * (abs(R) ** 2).sum(),
                2 * (abs(D) ** 2).sum(),
                (2 * (abs(H) ** 2).sum((0, 2, 3, 4)))[6:].max(),
                abs(np.linalg.eigvalsh(D[:, 6:])).max(),
                (abs(u.reshape(12, 4)) ** 2).sum(1)[6:].max(),
            ]
        )
for S in stats:
    print(np.round([np.min(S, 0), np.mean(S, 0), np.max(S, 0)], 4))
