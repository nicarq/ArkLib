# A three-digit projection price from five ordinary donors

Use the Full comparison of predict4.md and the weak root lift hypothesis of ../universal/complete.md. The latter gives the joint comparison of T₁ indices 65 through 109 with all other X₂ data retained, before L2 selection. Its exceptional mass is external and charged once on a bounded event. Replace the 45 products by full independent radix-16 digit grids at factor η^(45·2048)<1.01, η=2³²/p. Take just X₂ rows 24 through 28 as donors, holding unused grid entries fixed. These five complete rows lie in the grid interval [24128,29888). Any other comparison giving five independent complete rows, all non-donor inputs fixed, density ≤1.01 and preserving the fresh L2 table works as well. There are no pair, energy, occupancy or support screens. This is a price for the projection, leaving an incidence hypothesis on the excess as in predict4.md.

Use χ, g, ℓ°=⟨w,c₂⟩ of linear4.md with the specified five donors instead of eleven. Conditional on a prospective L2 mask tuple and non-donor data write

    zₖ=tₖ+Bxₖ,    B=[C₁P ⋯ C₅P],

where tₖ is the non-donor translation, Cᵣ is negacyclic mask multiplication, and xₖ consists of the independent logical digits. Let vᵢ be row i of B, eᵢ=‖vᵢ‖². Define

    f(u)=(15/16)(((u+8) mod 16)−7.5)+(15/256)(((u+136) mod 256)−127.5).

Then χ=Σₖᵢ gᵢ(zₖᵢ/256+f(zₖᵢ)) identically. Put b=Σₖᵢ gᵢ E f(zₖᵢ) on this comparison. Let b₃ denote the same value using only Fourier frequencies ±1,±2,±3 on ℤ/256. For frequency ℓ use the usual coefficient with negative phase, multiplied by

    exp(2πi ℓ(tₖᵢ−Σⱼvᵢⱼ/2)/256) ∏_{j:vᵢⱼ≠0} sin(16πℓvᵢⱼ/256)/(16 sin(πℓvᵢⱼ/256)).

Set C=Σ_{j in supports} log cosh(3wⱼ), over all 30 prospective masks. Define

    M=exp(3(χ−b₃)−C−L−.003),

where L is given below. On the original earlier subprobability restricted to good comparison paths, the selected-mask price satisfies E M≤1.01². Hence for the excess R of predict4.md computed with this M the following sufficient rows hold.

    ordinary cutoff     a     required E[1_eligible R] at most
       730000           4                   7
       730000           4.1                 1
       720000           5                  35
       705000           6                 535

Keep the same exterior event conventions as predict4.md, including its earlier-opening alternative. Run python3 -B fivepredict.py beside linear4.py and the other terminal scripts, after ../universal/frequency.py has verified the character bounds. The largest permitted unpriced remainder is still an assumption on the earlier law.

## Covariance on a column

Use the character argument of ../universal/frequency.md for five masks, without discarding any overlaps. Write G=.993612, G₀=.99348, U=.64. The true frequency representatives are ±i for i=1,…,7, and their aliases are the translates by 128. Other nonzero frequencies except 128 are called high. The combined Fourier magnitudes of f for each individual positive representative and its alias are bounded by the entries of

    A=(2.418,1.224,.827,.628,.508,.429,.372).

The first true magnitude is below 2.388, each alias below .03, the magnitude at 128 below .5, and the total below 41. The Fourier constant vanishes. The squared function has constant below 40, combined magnitudes below 16 and 6.3 for the first two residues, total below 465. These checks use rational cosine intervals on 512 f.

There are 155 support positions before Pᵀ, so eᵢ≥155. For true or alias low frequencies of magnitude l the marginal characteristic is bounded by G^(l²eᵢ) using the estimates through 14 of frequency.md. At frequency 128 it is zero, since each mask has odd weight and vᵢ has an odd coordinate per mask. A single alias costs at most 15⁻⁵ from these coordinates. A high frequency costs U^155. Thus

    |E f(zₖᵢ)| < 2,      E f(zₖᵢ)² < 53,
    3|b−b₃| ≤ 3·1024·.014163·41(15⁻⁵+G^(16·155)+U^155)<.003.

For distinct i,j use q=eᵢ+eⱼ, r=min(eᵢ,eⱼ), c=|⟨vᵢ,vⱼ⟩|. Let N be the total pre-packing overlap of the five supports at displacement i−j. Use Xᵢⱼ equal to the following sum as an upper bound on |Cov(f(zₖᵢ),f(zₖⱼ))|.

1. Charge 41²(U^(155−N)+U^155) for all pairs involving a high frequency by the unmatched-position argument of frequency.md, including the product of the marginals. This includes arbitrarily large N.
2. Charge .25 if 32 divides i−j for two frequencies 128, otherwise zero. Indeed in the binary field a kernel vector of Pᵀ is constant on each pair and zero on singletons, so its polynomial is divisible by 1+X³². Cyclic convolution by a reflected mask is invertible in the binary ring since its weight is odd. Thus distinct output parities are independent unless 1+X³² divides Xⁱ+Xʲ. This is the aligned-interval argument of column4.md.
3. Charge .06 Σ_{l=1}^7 G^(l²r) for one 128 and one alias by the residue-distance estimate. For one 128 and one true frequency, and for pairs of first harmonics with exactly one alias, charge .001 in total by the five odd-coordinate factors as in frequency.md. The argument for the first pair uses a zero marginal at 128.
4. Charge the true and alias first harmonics, respectively,

       2·2.388² (G^(q−2c)−G₀^q+G^q−G₀^(q+2c)),
       2·.03² (G^(q−2c)+G^(q+2c)+2G^q).

   For the true terms factor out the common mean phase. The joint and separate centered characteristics lie in positive intervals with endpoints G₀ and G to the respective squared norms q±2c and q. Subtract these intervals as in frequency.md.
5. For 1≤u≤v≤7 with v≥2 set k=u²q+(v²−u²)r, a=max(16,(u+v)²), z=2uvc. Add

       (2 if u=v else 4) AᵤAᵥ [2G^k+G^floor(16(k+z)/a)+G^floor(16 max(0,k−z)/a)].

   The marginal and joint lower costs use the exact minimum r of the two individual squared norms instead of the weaker lower bound in frequency.md. For either assignment the untruncated marginal sum is at least k. The remaining relative-sign calculation is unchanged.

## Log normalization

Use h=.95, c₀=16.51·.014163 and

    V=53‖g‖²+Σ_{i≠j}|gᵢgⱼ|Xᵢⱼ,    Z=(85/4)‖Bᵀg‖²/256²,
    L=1024 [ 4.5 Z/(1−h)+hV(exp(3c₀/h)−1−3c₀/h)/c₀² ].

The centered dot product of f in one column has absolute value ≤c₀ and variance ≤V, by |f|<14.51 and the bounds above. Use the exponential series from order two. The centered raw linear part has proxy Z. Hölder with weights h and 1−h then independence over columns bounds the exponential moment of 3(χ−ℓ°−b) by exp(L). Thus on the grid for fixed masks the mean of M is at most exp(3ℓ°−C). This last variable integrates to one over signs at every fixed support and non-donor state. Use first the 1.01 L2 selection domination, then the good-path donor comparison with L2 proposals fresh after dropping the pass indicator. No distribution conditional on passing is required. The table checks exp(−99+.000108·(cutoff−705000))(1+1.01² exp(a)+d)+exp(−94)<exp(−92).

See [the joint numerical check](cashreplay.md) for the final statistic and its limitations.
