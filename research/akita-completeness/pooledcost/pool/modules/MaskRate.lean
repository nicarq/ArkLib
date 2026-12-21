import Pool.Guard

namespace PooledCost.Mask

variable {n r : ℕ}

theorem rate_480 (h : Prefix n) (w : Raw r) (q : Fin r → ℚ) (large : Fin r → Bool)
    (hV : 480000000000 ≤ V h) (enabled : allowance h ≤ cutoff * scale)
    (ht : tail w large ≤ 3171118 / 10 ^ 9)
    (light : ∀ i, large i = false → q i ≤ 145 / 10 ^ 9 * V h)
    (heavy : ∀ i, large i = true → q i ≤ scale - allowance h) :
    maskBill h w q = 0 :=
  common h w q large _ _ _ hV (by norm_num) (by norm_num [beta]) (by norm_num)
    ht (by norm_num [scale, alpha, beta]) enabled light heavy

theorem rate_all (h : Prefix n) (w : Raw r) (q : Fin r → ℚ) (large : Fin r → Bool)
    (hV : 7726610880 ≤ V h) (enabled : allowance h ≤ cutoff * scale)
    (ht : tail w large ≤ 22378 / 10 ^ 9)
    (light : ∀ i, large i = false → q i ≤ 10553 / 10 ^ 9 * V h)
    (heavy : ∀ i, large i = true → q i ≤ scale - allowance h) :
    maskBill h w q = 0 :=
  common h w q large _ _ _ hV (by norm_num) (by norm_num [beta]) (by norm_num)
    ht (by norm_num [scale, alpha, beta]) enabled light heavy

end PooledCost.Mask
