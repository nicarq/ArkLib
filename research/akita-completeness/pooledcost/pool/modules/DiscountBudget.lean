import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace PooledCost.DiscountBudget

noncomputable def limit (loss : ℝ) : ℝ :=
  4/1000 - (2588+loss)/10^9 - 1/2^76 - (200/199)/65536

def invoice (a d beta excess high v c z : ℝ) : Prop :=
  a*v - d*c ≤ (1000421/995000) *
    (z/10^6 + (high/10000)^4 + beta*(excess/10^12 + 40*(229549/10^7)^4))

theorem combine {v c z a d beta excess high L tau ceiling : ℝ}
    (hd : 0 ≤ d) (ha : d*tau < a) (hm : L < v → c ≤ tau*v)
    (hb : invoice a d beta excess high v c z) (hz : z ≤ ceiling)
    (ht : (1000421/995000) *
       (ceiling/10^6+(high/10000)^4+beta*(excess/10^12+40*(229549/10^7)^4))
       ≤ (a-d*tau)*L) :
    v ≤ L := by
  refine le_of_not_gt (fun hv : L < v => ?_)
  specialize hm hv
  have hc : d*c ≤ d*(tau*v) := mul_le_mul_of_nonneg_left hm hd
  have hs := mul_lt_mul_of_pos_left hv (sub_pos.mpr ha)
  unfold invoice at hb
  linarith only [hb,hc,hs,hz,ht]

theorem logical {v c z : ℝ}
    (hm : limit 2596 < v → c ≤ 172226593/10^9*v)
    (hb : invoice (1438727986068/10^15) (2270341/10^9) (2796361/10^9)
      251571 (264056/1000) v c z)
    (hz : z ≤ 3628842740/10^9) :
    v ≤ limit 2596 := by
  refine combine ?_ ?_ hm hb hz ?_ <;> norm_num [limit]

theorem physical {v c z : ℝ}
    (hm : limit 5909 < v → c ≤ 172245354/10^9*v)
    (hb : invoice (1418514654523/10^15) (2329599/10^9) (2817658/10^9)
      251571 (264056/1000) v c z)
    (hz : z ≤ 3504679571/10^9) :
    v ≤ limit 5909 := by
  refine combine ?_ ?_ hm hb hz ?_ <;> norm_num [limit]

theorem wholeLogical {v c z : ℝ}
    (hm : limit 2596 < v → c ≤ 172226593/10^9*v)
    (hb : invoice (1457689165067/10^15) (2270341/10^9) (2818679/10^9)
      254946 (264056/1000+(43697/1000)/50) v c z)
    (hz : z ≤ 3697158290/10^9) :
    v ≤ limit 2596 := by
  refine combine ?_ ?_ hm hb hz ?_ <;> norm_num [limit]

theorem wholePhysical {v c z : ℝ}
    (hm : limit 5909 < v → c ≤ 172245354/10^9*v)
    (hb : invoice (1434673867072/10^15) (2329599/10^9) (2840207/10^9)
      254946 (264056/1000+(43697/1000)/50) v c z)
    (hz : z ≤ 3561849229/10^9) :
    v ≤ limit 5909 := by
  refine combine ?_ ?_ hm hb hz ?_ <;> norm_num [limit]

end PooledCost.DiscountBudget
