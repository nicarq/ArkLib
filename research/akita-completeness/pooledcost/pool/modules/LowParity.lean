import Pool.PackedLanes

namespace PooledCost.LowParity

open LowCover Independent EventPlanes

def paid (x : ℕ) : ℕ := if x%8 = 0 then 0 else 1

def signs (x y z s : ℕ) : ℕ :=
  let pair := fun r => paid (x+y+r) + paid (8-x+y+r) + paid (x+(8-y)+r) + paid (8-x+(8-y)+r)
  pair (z+s) + pair (8-z+s)

def penalty (x y : ℕ) : ℕ := if x%2 = y%2 then 12 else 8

def valid (x y z a b c d : ℕ) : Prop :=
  let same := x%2 = y%2 ∧ y%2 = z%2
  8*(a+b+c) + (if same then 20*a*b*c else 0) ≤
    signs (x*a) (y*b) (z*c) (4*d) + penalty x y*a*b + penalty y z*b*c + penalty z x*c*a

instance (x y z a b c d : ℕ) : Decidable (valid x y z a b c d) := by
  unfold valid
  dsimp
  infer_instance

set_option maxHeartbeats 2000000 in
theorem cases_checked : ∀ (x y z : Fin 3) (a b c d : Fin 2),
    valid (x.val + 1) (y.val + 1) (z.val + 1) a.val b.val c.val d.val := by
  decide

theorem witness : signs 1 1 2 0 = 6 := by decide

theorem mixed (s x y z : ℚ)
    (h : 93/16 - (3/2*x+y+z) ≤ s)
    (hx : x ≤ 246/1000*(31/16)) (hy : y ≤ 246/1000*(31/16))
    (hz : z ≤ 246/1000*(31/16)) :
    3834/1000 ≤ s := by
  linarith only [h,hx,hy,hz]

theorem selected {n : ℕ} (w : Raw n) (energy first quotient : Fin n → ℚ) (actual : ℚ)
    (hf : (1-525779/10^9) * mean w first ≤ firstError)
    (hq : (1-525779/10^9) * mean w quotient ≤ quotientError)
    (he : ∀ i, energy i ≤ 1024*14336-7133696+7133696*first i+191856*quotient i)
    (hs : (1-17272/10^14) * actual ≤ mean w energy) :
    actual ≤ 7546757 := by
  have h := average_le w he
  rw [mean_add, mean_add, mean_const, mean_scale, mean_scale] at h
  norm_num [firstError, quotientError] at hf hq
  linarith only [hf,hq,hs,h]

end PooledCost.LowParity
