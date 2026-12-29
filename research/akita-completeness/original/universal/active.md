# Sparse and omitted-coordinate alternatives


Run python3 -B active.py. An active row or column contains a nonzero physical entry before the fold. Let h,m be these counts in Xᵢ. The zero rows contribute no opening or image. Each active row contributes at most one opening and nᵢ images, with nᵢ = 8,7,8 for i=3,4,5. One degree-128 field polynomial contributes at most Dᵢ = 224(6·16²+4), 224(5·32²+4), 224(5·32²+4) respectively, by the centered representative interval and Stock.pack. The L3 fold additionally has at most 41664 in binary cells, since each of 768 words has at most 31 ones and carries one fixed weight through its planes. All subsequent folds have empty suffix.

Each passing response has ≤m active output cells. Its two balanced digits contribute at most 2m·224(b/2)² at radix b. For i=4,5 sharpen this using the actual response energy cap Sᵢ. The high digit vector is (z−r)/64 with r the balanced low vector. In the output weight the squared norms of z/64 and r/64 are bounded by 2Sᵢ/4096 and 56m. Apply squared triangle with positive parameter L and the factors 1+1/L and 1+L. The checker minimizes over positive integers L<500 and adds the low-digit bound m·224·32². Write Rᵢ(m) for the resulting response bound.

On **every** pass the new energy is at most
    Rᵢ(m) + suffix + h(1+nᵢ)Dᵢ.
The third column of active.py is the largest sufficient m for each i,h. Examples for X₃→X₄ include h≤2,m≤163 and h≤5,m≤82. The fourth column uses the alternative
    Rᵢ(m) + suffix + hDᵢ + Hᵢ + Cᵢ
with Hᵢ from original/images.md, dropping Cᵢ only on Cᵢ≤0. Apart from the one image exception per stage, the second display bounds the new energy for every reached pass. It covers X₃ with m≤80 regardless of active row count on the indicated correction test. For arbitrary Cᵢ simply keep its actual signed value. Both paths bypass all earlier donor assumptions. The L5 range test remains separate.

A direct sufficient L3 admission test uses eⱼ equal to the sum of the 12 physical squared norms in column j of X₃. The .2625 subgaussian proxy of original/l3/shape.md gives failure probability at most
    128 Σⱼ [exp(−496²/(.525 eⱼ)) + exp(−529²/(.525 eⱼ))],
with zero cost on eⱼ=0. Each coefficient is a signed permutation of the entries projected on the independent prospective masks, so the sum uses no independence between outputs. If all eⱼ≤38000, this is below .975, since 496²/(.525·38000)>12 and exp(12)>140000 by the first 19 Taylor terms. In particular at most two active rows per column always suffice (each packed logical radix-16 cell has squared norm ≤14336). This does not imply sparsity of the reached columns for an arbitrary low-rank request.
