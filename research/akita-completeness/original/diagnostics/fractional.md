# Fractional tests on uncovered L3 histories

Keep [equation (2)](shift_budget.md). For each request average the
price D over passing, uncovered fresh histories with their original
weights. In all formulas a denotes the first six fresh L3 masks and b
the remaining six. At a completed output x write M(a) = E_b N(x,a,b)
and v(a) = 1−M(a). The required price is

    D = (1−40 U)₊,    U = E_a v(a)₊.

## Exact optimization and cost of grouping

Partition a by a finite label i. Set

    Vᵢ = E_a 1ᵢ v,    Pᵢ = E_a 1ᵢ v₊,    Nᵢ = E_a 1ᵢ (−v)₊.

[Overflow.best_gain and best_attained](../OverflowLaw.lean) show that
the largest linear saving ∑ wᵢ Vᵢ over every vector of real weights
in [0,1] is ∑ (Vᵢ)₊. Choose weight one exactly on nonnegative classes.
This solves the linear optimization for a fixed law. Fractional weights
can still help with excess thresholds on several different outcomes.

[Overflow.class_sum and gain_split](../OverflowLaw.lean) give the exact
loss of using these classes, at **every** rank.

    U = ∑ (Vᵢ)₊ + ∑ min(Pᵢ,Nᵢ).

Only classes containing both positive and negative savings lose
anything. If the classes are chosen after seeing x, the first sum
alone suffices whenever its price meets the budget.
[Overflow.equation_two_of_classes](../OverflowLaw.lean) checks this
implication with the same coverage predicate and zero on a failed
fresh proposal. It leaves the integrated class estimate open.
A proof can also retain any lower bound on the second sum.

## Weights fixed before further setup readings

Now x varies with an unobserved uniform random variable u, for example
the remaining points of an affine setup fiber. Fix the labels and the
weights before observing u. Write Z(u) = ∑ wᵢ Vᵢ(u). For **every** such
choice E Z ≤ ∑ (E Vᵢ)₊. The order of expectation and positive part
matters. A small right side obstructs even the clipped price used in
the fractional comparison. Indeed Z ≥ −65535 since N ≤ 65536, so

    1/40 ≤ Z + 65536 (1−40 max(0,Z))₊.

Split at Z = 0 and Z = 1/40. Thus if ∑ (E Vᵢ)₊ ≤ .024, the mean
clipped price is at least 2⁻²⁶. [Overflow.early_obstruction](../OverflowLaw.lean)
proves this without an independence hypothesis on the columns. The
[separate excess calculation](shift_budget.md) cannot lower this
price, since it replaces the total excess by a sum of positive parts.
This is a lower bound on a proof cost. It leaves the exact D and the
probability of the earlier observation unresolved.
