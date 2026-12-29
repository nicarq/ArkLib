# Averaging the raw T₁ contribution in the L4 predictor

This is a replacement for the supported sign price C in fullray.md. It uses the weak lift of ../universal/complete.md and no independence among the early T₁ products. It does not require a random ordinary root point. Run maskaverage.py beside the other terminal checkers.

## What the final inequality needs

On the Full exterior of cash4.md calculate W as in fullray.md, with the binary grid, actual O₂ and the stipulated means on T₂. In the eligible earlier subprobability of that result put

    M = D exp(Q−P+3ℓ°−Cbar),
    R = (W−1−exp(u) M)₊.

Here D is the opening factor in opened.md or the constant 1. Q is the actual Rayleigh statistic of fullray.md, P its five-row price. Use the fullray.md table unchanged. For example with u=6.5, at the 705000 reference one still needs E[1_eligible R]≤268. Indeed the new E[1_good M]≤1.01², giving

    exp(−99) (1+1.01² exp(6.5)+268) + exp(−94) + 2⁻¹⁴⁷ < exp(−92)

for the indicated joint E₄ event under the same premises, apart from external earlier comparison exceptions including the weak lift exception. The 2⁻¹⁴⁷ endpoint loss is paid once on the original law. The opening cutoff convention, admission, setup and comparison premises of fullray.md are unchanged. This is an alternative way of bounding the earlier moment. It does not establish the remaining residual estimate. Only the replacement for C is free of direct T₁ entries. Q, P, ℓ° and D retain their original dependencies.

## Replacement computed before the L2 masks

Use 30 rows of 1024 physical cells of 128 entries each in X₂. Use g and the definition of ℓ° of linear4.md with the five substituted rows 24 through 28. For physical vector v let L(v) have entries 4 gᵀ Rᵢ v, where Rᵢ is signed negacyclic shift by i. Write wᵣ=L(mean cell of row r) so ℓ°=Σᵣ⟨wᵣ,cᵣ⟩, since 1024/256=4. The five rows use M₀, the packing of logical −1/2. Put G=9·.2625/2=1.18125. Define

    Z(v) = log E exp(3⟨v,c⟩) ≤ G ‖v‖²

using one prospective original L2 mask c. The expectation is the mean of the products of cosh(3vᵢ) on the colex prefix, and the inequality follows from ../l3/shape.md. Either the exact value or the upper bound may be used.

T₁ occupies cells [15808,29888). In rows 15 and 29 take wᵣᵘ computed on only the other 448 and 832 cells respectively, dividing by those counts. Use

    Cbar = 1.223 + Σ_{r=0}^{14} Z(wᵣ)
           + G ((7/16) ‖w₁₅ᵘ‖² + (13/16) ‖w₂₉ᵘ‖²).

These quantities use Z₁, O₁ and the row 29 suffix only. Those data may be correlated with T₁. In particular, no conditioning on the suffix is allowed when invoking early-product marginal uniformity.

## Proof and measure

After the stopped L2 comparison at factor 1.01 apply complete.md on the reached pre-L2 law. Keep the earlier eligibility indicators needed for this comparison. Use the uniform digit grid on products 65 through 109 with density η^(45·2048)<1.01, η=2³²/p. The other products and all other X₂ cells are retained as in that comparison. This defines the comparison subprobability ν before L2 proposals, with both 1.01 factors external. Use the independent binary grid and fresh L2 point of fullray.md. The L2 endpoint exception remains excluded until after the conditional five-row estimate.

Fix the non-donor X₂ cells, binary grid, prospective L2 masks and endpoint. P, D, ℓ° and Cbar are then fixed. Integrate exp(Q−P) over the five independent donor rows by fullray.md, obtaining at most one outside the endpoint exception. Drop that indicator, then integrate D at the fresh point by opened.md. Conditional on the non-donor data, integrating the prospective masks now gives exp(Σ Z(wᵣ)−Cbar). This is where mask independence is used. It is not applied after first-success conditioning.

The donor contribution is at most 5G ‖L(M₀)‖²≤.429. The other raw T₁ cells split into 140 aligned blocks of 64, each within a single X₂ row and a single product. Each block contains all eight radix-16 planes of 1024 words by Stock.decompose with width 256. Write Wₐ=L(mean cell of block a). Convexity of squared norm in each row, including the two partial rows, gives

    Σ Z(wᵣ)−Cbar ≤ H−.794,     H=(G/16) Σₐ ‖Wₐ‖².

All retained data terms have canceled pointwise. Under ν, E exp(H)≤exp(.794). For this step use Jensen over 140 blocks. For a late block use its grid marginal. For any early block the original row of S₁ is fixed by the input, fixed ordinary query and passing root mask. The product on the original setup is zero or marginally uniform by ../universal/marginal.md. To apply this, integrate unused late grids to one and drop the earlier good and stopping indicators. The remaining contribution for each such block is bounded by its original marginal integral, as the comparison has retained the early product and respected the earlier law. The L1 stopped path has mass at most one conditional on that setup and root history, and the early product does not depend on its L1 mask. No independence of early products or of early and other retained X₂ readings is used. This proves the M estimate after restoring both external factors.

## Block arithmetic and Hölder use

The certificate gives ‖g‖²≤B=.000001759, m²=‖L(M₀)‖²≤.072478661 by rational cosine intervals. For packing matrix A, ‖A‖²≤2. The rows gᵀRᵢ form a real negacyclic convolution matrix up to row or column reversals and signs. Its squared singular values come in conjugate pairs and sum to 128‖g‖². Consequently ‖LA‖²≤16·128B and ‖LA‖_F²≤32·128B. On a grid of n cells the centered Wₐ has subgaussian proxy matrix (85/4)(LA)(LA)ᵀ/n by independent centered bits. Its norm is at most v=(85/4)16·128B/n and trace at most 2v. Gaussian linearization at t with 2tv<1 and −log(1−x)≤x/(1−x) give

    log E exp(t‖Wₐ‖²) ≤ t(m²+2v)/(1−2tv) + 16n·99/p.

The last term covers η^(16n) for true field marginals. Identically zero blocks cost nothing. For Eν exp(aH) take n=64, t=aG·35/4 by exponential Jensen. At a=1,2,4 the log prices are .794, 1.64, 3.45. In particular any retained nonnegative F obeys

    Eν F exp(H) ≤ exp(.82) (Eν F²)^(1/2)
    Eν F exp(H) ≤ exp(.8625) (Eν F^(4/3))^(3/4).

These are unconditional on other X₂ entries. They remain valid if F depends on the same products. They are separate alternatives to the cancellation above.

On the original law without a weak lift, one can also price the analogous H on all of products 0 through 108 outside the marginal.md exception 2⁻³²⁰. Group each 256-word chunk by the first or last 128 positions and take the eight planes together, so n=8 and the 128 underlying words have the required marginal. Give each block weight G·8/1024. With h=109/8 the log price at t=Gh is 2.14. If omitting the five substituted rows use h=69/8, log price 1.160. These two standalone bounds exclude product 109. They give no independent donor substitution.
