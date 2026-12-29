# Retaining the actual trace in a smooth colex bound

Use the original prospective L3 mask law and any fixed earlier matrix in signed4.md, before selecting a proposal. This lemma is independent of any estimate on the frequency of such matrices. It improves the deterministic matrix test in envelope4.md. In particular the determinant now begins at order two. It requires no subtraction that preserves positive semidefiniteness.

## Gaussian lemma

Let f be twice continuously differentiable on real Euclidean space, with 0 ≤ Hess f ≤ A and A symmetric of norm below one. Write P_t for convolution with a Gaussian of covariance tI and m=E ∇f(Z) for a standard Gaussian Z. Then

    log E exp f(Z) ≤ E f(Z) + ½ mᵀ(I−A)⁻¹m
                             + ½[−log det(I−A)−tr A].

For 0≤t≤1 set R=(I−tA)⁻¹, h=P_t f, v=∇h, D=Hess h and

    U=h + t vᵀRv/2 + [−log det(I−tA)−t tr A]/2.

Write L=∂ₜ−Δ/2. We have Lh=Lv=0, (tR)'=R² and

    LU = ‖Rv‖²/2 + t tr(R(A²−D²))/2,
    ∇U = (I−t(A−D)) Rv.

The gradient norm is at most ‖Rv‖ because 0≤D≤A. The trace difference is nonnegative. Indeed the eigenvalues of D sorted decreasingly are bounded termwise by those of A by the variational principle. The trace tr(RD²) is at most the scalar product of the sorted eigenvalues of R and D², since the matrix of squared entries of an orthogonal basis change is doubly stochastic. The eigenvalues of R are ordered as those of A. This proves L exp U≥0.

For the integration step use the isotropic majorant λ‖x‖²/(2(1−tλ)), λ=‖A‖, directly from ‖v‖≤O(1)+λ‖x‖ and h≤O(1+‖x‖)+λ‖x‖²/2. Only the isotropic bound is needed. Its Gaussian integral at covariance (1−t)I has uniform slack since λ<1. Differentiate P_(1−t) exp U(t,·) at zero on each compact interior time interval and integrate by parts. Its derivative is P_(1−t)(L exp U)≥0. Pass to the endpoints by domination. The same proof with the isotropic bound alone avoids any commutation of A with D. The values at zero and one give the claim.

## Application

Write G=A_sourceᵀA_source=UUᵀ+H, U having two columns, H positive semidefinite. At tilt T use C=2TH, s=.283 and require s‖C‖<1. For a site z of the leading two-dimensional Gaussian in envelope4.md put b=√(2T)Uz. Choose one activity a per row at this site. Put B the sum of the smooth product envelopes and use

    f(y)=B(b+√C y).

By the one-coordinate formula of envelope4.md this has Hessian between zero and sC. Its log Gaussian integral is thus at most

    Σ_r c(a_r) + Σ_i E[g_{pᵢ}(bᵢ+√Cᵢᵢ Z)+γ(bᵢ²+Cᵢᵢ)]
    + ½ hᵀ C(I−sC)⁻¹ h
    + ½[−log det(I−sC)−s tr C],

where c is the row normalization in B, pᵢ its ordinary or pinned activity, hᵢ=E g'_{pᵢ}(bᵢ+√Cᵢᵢ Z)+2γbᵢ, and Z in these formulas is one real standard normal. Skip absent sites, using zero there. Integrate the resulting positive majorant over z or use the finite leading lattice of envelope4.md. If the two columns use the leading eigenvectors, h in the quadratic may be replaced by h−βb for any scalar β and then that term bounded by T‖H‖‖h−βb‖²/(1−2sT‖H‖). Taking the actual projection off both eigenvectors improves it. All terms are deterministic one-dimensional integrals or matrix operations on known earlier data.

An elementary alternative to numerical quadrature is to bound the g term by log(1+pᵢ exp(Cᵢᵢ/2) cosh bᵢ) by Jensen. For certification by subdivision on the real line, g' is increasing, so use endpoint intervals weighted by Gaussian mass. For g itself use its secants. On the tails use |g'|≤1 and g(x)≤log(1+p)+|x|.

## Status

The diagnostic heat.cpp uses the leading eigenvectors and five-node Gauss–Hermite approximation on a shortened lattice. Its displayed numbers are not certified bounds. The preceding inequalities concern the original, unshortened Gaussian integral. They give a deterministic test and do not by themselves estimate the earlier average required by signed4.md.
