# Pricing the carried middle pair

Start with [openings.md](openings.md). Under the ideal shared-tape law for the four-shift signed rank-one root defined there and the zero ordinary query, the original selected response satisfies
$$
 \mathbb E[1_{R_2}D]\le 4{,}606\cdot10^{-9}+\mathbb E[1_{R_2}D_H]
$$
at guard 800 and 80% of the credit. The joint fee is 1,243 ppb and the projection fee is 3,363 ppb. The remaining prospective mask cost uses only the actual high digit pair extended by clipping on failures. It retains the original images and prefix multiplier. The last section of openings.md defines that expectation and a looser sufficient test without image prices. [The joint comparison](../jointcost/README.md) bounds the full response for this input directly. Its fee replaces this intermediate estimate.

1. [middle.md](middle.md) derives the conditional moment and positive-part price. It also covers the periodic middle-only case and a constant-row example.
2. [signed.md](signed.md) proves that a signed rank-one vector supplies thirteen joint T1 blocks. Its constant-polynomial root differs from the four-shift root.
3. [openings.md](openings.md) verifies the modifications for the four-shift root and covers all 240 opening cells, including blocks 12 through 14.

## Replay

Run `bash check.sh` in this directory. The eight checks run sequentially and compare their output with the corresponding logs byte for byte.

| Scripts | Check |
|---|---|
| layout.py | The periodic split, occupied pairs and constant-row example |
| full_layout.py, full_control.py | The signed pivots, eleven slope submatrices and all 52 native halves |
| project.py | The four-shift input and the additional opening fee |
| project_control.py | Extension arithmetic, raw reconstruction on two test vectors and the full scalar range for the high extension |
| book.py, controls.py | Directed Fourier costs, grouping, original tariff and eleven comparison rows |
| full_bounds.py | Thirteen-block comparison rows used for the signed examples |
