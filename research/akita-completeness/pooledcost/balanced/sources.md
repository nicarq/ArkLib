# Mathematical search and limits

These checks use the local IACR Graphify snapshot
`42e3510924888a4a21dbb5a8d8c09db639c15328f832146ea597e8d5511f19a2`.
The PDF checks below refer to the pagination of the frozen copies.

* “How are conditional probabilities of a large sum of bounded dependent random variables controlled by positive parts and convexity?” led to [2026/2032](https://eprint.iacr.org/2026/2032), [page 21](http://192.168.1.112:8765/v1/papers/2026/2032/pdf?snapshot=42e3510924888a4a21dbb5a8d8c09db639c15328f832146ea597e8d5511f19a2#page=21). It suggested keeping the positive part until the conditional distribution has been specified. The independence required for the antichain comparison on page 39 is unavailable across physical columns.
* “How can conditional probability quantify repeated trials with shared randomness and rare bad events?” and “Probability inequalities for bounding the upper tail of a sum by the method of higher moments” suggested retaining the whole sum before charging an event. See [2022/162](https://eprint.iacr.org/2022/162), [page 13](http://192.168.1.112:8765/v1/papers/2022/162/pdf?snapshot=42e3510924888a4a21dbb5a8d8c09db639c15328f832146ea597e8d5511f19a2#page=13), and [2026/733](https://eprint.iacr.org/2026/733), [page 6](http://192.168.1.112:8765/v1/papers/2026/733/pdf?snapshot=42e3510924888a4a21dbb5a8d8c09db639c15328f832146ea597e8d5511f19a2#page=6). The second source prompted checking the direction of truncation when events overlap. Neither paper supplies the joint probabilities in this experiment.
* “How can exponential tilting and characteristic functions bound the tails of weighted Rademacher sums under sampling without replacement?” yielded no result that controls the shared masks here. The signed-list recursion and paired rounding were proved directly.

The arguments use no empirical distribution from a paper. The exact [comparisons](rounding.md), [fixed-history retry step](opening.md) and [integral bounds](events.md) give the assumptions and calculations used here.
