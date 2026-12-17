# Checks and limits of the compression calculation

[Statement](argument.md) · [Experiment](setup.md) · [Rank proof](rank.md) · [Energy proof](energy.md)

## Sources and outside input

I used the IACR library with Graphify to look for [Akita setup reuse](graph.json) and [finite rank arguments](matrix.json). The source for reuse of the setup prefix is [Akita, page 32](../refs/akita.pdf#page=32), also available in the [IACR report](https://eprint.iacr.org/2026/1983), the [public text](https://opencryptology.org/2026/1983/text) and the [frozen library PDF](http://192.168.1.112:8765/v1/papers/2026/1983/pdf?snapshot=f166a33b45060d8e559ddfd8740d26ccf5b6b12dbff6cecbe00c4bc0b897b23b#page=32). The retrieved PDF and retained copy have SHA-256 f35c9a3ae56b515789ab8ce90267d34f60785454ef0c75bfcf1470712278d5b5. The [layout sources](setup.md#layout-checks) specify the order of the ordinary quotients and the two compression layers. The probability bounds here are new calculations under the stated assumptions.

The [consultation question](question.txt) invited Claude Opus 5.5 at xhigh to use the IACR skill with Graphify. Claude [reported](opus.json) that it could not access the tools. It suggested correcting on reserved columns and observed that for linear maps on the same space, $N(\ker L)=T$ if and only if $N(V)=T$ and $L(\ker N)=L(V)$. The suggested construction depended on finding reserves with no fresh entries in any output. Here we correct the fixed rows and count the possibilities for linear relations on the other rows. This allows random entries in the reserve. Claude did not check that extension or the final numbers.

## Reproduction

Run the following commands from the private research directory. The [script](replay.sh) uses a temporary directory for all generated data and compares output against the retained records. It needs Python 3.11 or newer, little-endian 32-bit and 64-bit integer files, C++17 with 128-bit arithmetic and the [existing Lean environment](../lean-check.sh) with Lean 4.36.0 and Mathlib.

~~~sh
bash law/replay.sh --local
bash denseb/replay.sh --local
bash denseb/replay.sh --probes
~~~

Running the last script without arguments runs all three stages. The separate runs produced the [baseline record](baseline.log), [main record](local.log) and [eight-draw replay](fresh.log).

* The [rank program](check.cpp) tests both residue fields, the common high-image columns, the early challenge inverse, the fixed rows, the [moving minors](minors.hpp), and the full scalar ranks in the [correction solver](correct.hpp). The [sampled case](rank2.log) attains 510, 2,044 and 4,095.
* During development, the reconstruction of a vector in the plus component used the active minus component by mistake. The first end-to-end perturbation changed opening and A2 outputs. The solver now passes the component explicitly and checks every reconstructed vector against every row of its basis. I repeated the three certificates and all eight original additional seeds after this fix. The retained results use the corrected solver.
* The [constructed direction](construct.cpp) changes 14,717 field words. It fixes the earlier products, the six fixed A3 rows in each group and all 300 T2 images. It changes B2. The [Python reconstruction](verify.py), using [integer polynomial multiplication](../law/verify.py) with 96-bit spacing, independently checks the two early compression chains, S2, T2, D2, S3, the 768 fixed coefficient tables and the effect of the perturbation on the earlier products and B2. See the [construction log](construct.log) and [reconstruction log](verify.log). One direction alone does not prove surjectivity.
* The [eight unit tests](test_dense.py) check the parameters, layout, ranks, minor addresses, tail grid, probability budgets and seed-to-output consistency. The [ten Lean lemmas](Correction.lean) cover the correction equivalence, the reserve and local elimination steps, a shift identity, field cancellation, counting arithmetic, the rank union budget, the pair inequality, the response-plane inequality and the final probability sum. The [axiom report](lean.log) lists only standard Lean axioms. The last lemma takes its component bounds as hypotheses. The rank and probability arguments as a whole remain written proofs with finite computations. No full Lean proof, human review or end-to-end prover run is claimed.

## Reading the sample

The [sampling plan](plan.md) fixes the root, selectors and first proposals. The [saved seeds](independent.bin) reproduce all [eight outcomes](corrected.log). The exact one-sided 95% lower confidence limit for eight passes out of eight is $0.05^{1/8}$, or 68.76% rounded down, under the independent identically distributed seed model. This follows by setting the probability of eight passes to 0.05 in the [exact binomial calculation](https://www.itl.nist.gov/div898/handbook/prc/section2/prc241.htm). It refers only to the rank certificate in this sampling experiment. The [additional conditional energy bounds](additional.jsonl) are exploratory. They concern randomness remaining after each set of earlier observations in the ideal model, even though each file records one representative tape.

The experiment does not justify treating the coefficients of a fixed public seed as random after observing the complete seed. It does not cover nonzero early opening selectors, arbitrary root placements, all later folds or histories failing the sufficient tests. No implementation, transmitted proof, verifier rule or protocol cap changes.
