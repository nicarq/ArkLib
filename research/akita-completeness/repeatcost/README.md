# The response and all 300 images at rank one

Take one nonzero row V of 512 length-2,048 polynomials over $F=\mathbb F_q$, $q=2^{32}-99$. Its five balanced radix-128 planes per polynomial give the 2,560 entries of the root digit row, denoted by $V_c$. Repeat the row 1,024 times with signs $\sigma_i\in\{-1,1\}$ of period dividing 256. In the signed version require the encoded negative to have digits $-V_c$. The all-positive version has no such restriction. An active entry is a unit on both large factors by the [short-pair argument](../retained/argument.md#scope), so the matrix has rank one in each.

Under the [tests below](#which-fixed-rows-qualify), for every fixed admitted input and ordinary query on the [honest ideal setup](../historymass/README.md#experiment),
$$
 \boxed{\mathbb E[1_{R_2}D]\le5506\cdot10^{-9},
              \qquad\Pr[H_3]\le0.002844177.}
$$
Here D denotes the [original pooled response charge](../residualrank/response.md) and $H_3$ denotes reaching and exhausting L3. The latter estimate includes the response. These use the [split case](../carriedcost/README.md) with the original shared tape, proposal, stops and the [73,231-byte plan](../refs/schedule-catalog.tsv#L94). No assumption of independence after selection is needed.

In either row count below the [exceptional fraction](tables.md) is less than **$2^{-45757}$**. Outside it the tests suffice simultaneously for every ordinary query and, in the second count, every one of the $2^{256}$ choices of signs.

* Count all $q^{2^{20}}$ assignments of the canonical words of the common row for the all-positive case.
* For the signed case count all assignments of those words for which the five digits negate exactly. This uses the uniform measure on the full set of such rows.

Each count concerns assignments of a **single** row. An application can concentrate on the exception. The estimate applies after fixing an admitted table outside it. A selected table need not come from either uniform distribution. This count also gives no assertion about one specified row inside the exceptional set.

## Which fixed rows qualify

Write $U_j$ for the setup entries in $R_{2048}=F[X]/(X^{2048}+1)$. A common T0 image $x=\sum_c V_c U_c$ gives all 1,024 images $\sigma_i x$. Use [the actual L0 radix and quotient placement](../reference/profiles.cpp#L57) and [the two opening evaluations](../moving/points.hpp#L87). For a prospective L0 mask tuple, let $m$ be the signed sum of masks, embedded with stride 32. Its chance of being zero is at most $2^{-128}$ by fixing all but one mask. For $m\ne0$ the [row test](tables.md#one-mask-sum) uses the following sufficient conditions.

1. Some $V_c\ne0$ at $c\ge1408$. Thus one tail entry repairs x on any variation below 1,408, separately in each large factor. In particular the first 640 entries are uniform given x.
2. On an L0 pass, the 60 response rows of S1 have full rank in each large factor modulo rows 60 through 108. It suffices to pay a raw exception of $2^{-100}$ in the joint experiment of the prospective masks and x.
3. For each of the sets $0,\ldots,31$ and $32,\ldots,59$, the differences between S1 rows at common Boolean lane and slot choices span $F^{128}$. Here each evaluation gives the 128 positions of the E1 input. It suffices to have this on every passing nonzero mask sum.

The rank-one relation is useful in two places. On the 43 pure rows of T0 digits the rows of S1 repeat after eleven, because $11\cdot256$ slots advance 256 root labels. Each pair of physical channels therefore has ten different late products on a bank of eleven. And the eight B0 compression slices use only two different products. This limits how many earlier reductions are needed when counting the first B1 quotient on [block 29](images.md#the-first-compression-product-in-block-29).

## The probability estimate

The [response projections and openings](response.md) supply the two local comparisons, opening witnesses and old-cell estimates used in the [carried price calculation](../carriedcost/README.md). The [image proof](images.md) supplies the 29 groups of ten and the ten singletons with selected loss below $2^{-59}$. Thus both denominators and the original image-cell prices use exactly the earlier comparisons. These are comparisons of nonnegative integrals on a common retained measure. They allow different exposure orders for different terms. Apply the general split line with its unchanged $427\cdot10^{-12}$ total reserve.

Run [`bash check.sh`](check.sh) in this directory. [The row count](tables.log) and [the placement and image calculation](cover.log) use exact arithmetic. [The controls](controls.log) reconstruct counts and offsets separately. See also the [signed-copy replay](../signedcopies/check.sh) and the [eight price pairs](../carriedcost/verify.log). These are written probability arguments with finite calculations.
