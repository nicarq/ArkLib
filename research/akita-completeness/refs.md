# Source record

The pinned [LayerZero Labs Akita revision](https://github.com/LayerZero-Labs/akita/tree/b5cd0fb1736bcbfc7ce39d4f96d4a19095471f96) supplies the two polynomial majorants, reference table and model code. [paths.txt](refs/paths.txt) maps each saved filename to its repository path. [sha256.txt](refs/sha256.txt) pins all input snapshots for the covariance checks. The covariance checks read pinned inputs as data. The later [independent replay](independent/README.md) compiles a hash-checked public Rust packing function.

- [Akita, 22 November 2026](https://eprint.iacr.org/2026/1983). The [local PDF](refs/akita.pdf) has 179 pages. Use pages 153 to 155 for the sandwich and accepted mass, 165 to 168 for the conditional energy argument and 169 to 172 for the planner model. [Extracted text](refs/akita.txt) is searchable. Mathematical symbols in extraction can be lossy.
- [Selection policy](refs/selective-l2-fold-security-sizing.md) under “Measured challenge covariance” describes orbit tests and the 3% envelope.
- [Planner source](refs/response_model.rs) lines 1 to 45 and 190 to 204 define the energy cap. The table and the code do not guarantee that the modeled source energy is correct for every history.
- [Stream law](refs/stream.rs) lines 10 to 29 distinguish the truncated rank interval from the full filtered shell.
- [PikkuFold, Lemma 19](https://eprint.iacr.org/2026/1809) gives a related rejection tradeoff. It does not establish the conditional source bounds needed here.
- [Thorns in Polynomial Convolution](https://eprint.iacr.org/2026/1022) discusses dangers of assuming independent coefficients after convolution. Its Gaussian model does not determine Akita's discrete law.
- The [Graphify lookup](refs/graph.json) is included for provenance. The covariance bound uses the mathematical argument in this folder. It does not take the search results as proofs.
- [NIST DLMF](https://dlmf.nist.gov/10.9) gives the standard angular Bessel representation. The remaining integration identities follow in [annulus.md](annulus.md).

The catalog row for the current fp32 dense 30-variable profile lists 73,231 bytes. The illustrative schedule in the paper has different costs. No claim in this work equates the two schedules.
